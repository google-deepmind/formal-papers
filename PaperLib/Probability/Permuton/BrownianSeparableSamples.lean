module

public import PaperLib.Combinatorics.PermutationPattern.Separable
public import PaperLib.Probability.Permuton.VervaatBrownianSeparable

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Sampled Permutations and Corner Corridors of the Brownian Separable Permuton

Finite-sample combinatorial structure, exact descent distribution, and corner-corridor geometry of
the biased Brownian separable permuton indexed by `p : unitInterval`:

1. Quenched and annealed separability of sampled permutations, Cartesian excursion-sample bridge
   (`sampledPermLaw_brownianSeparablePermuton_eq_map`,
   `ae_cartesian_inducedPatternPerm_brownianSeparable`), exact `Binomial(n - 1, 1 - p)` descent
   law, and fourth centered moment bound `3 * (n - 1) ^ 2`.
2. Almost-sure open corner corridors `(t₀, m₀) ⊆ (0, δ)` for `0 < p < 1`, yielding positive mass
   in bottom-left and top-left `ε`-corners for every `ε > 0`.

All results are proved under standard Lean axioms.

## References

* Valentin Féray, Kelvin Rivera-Lopez, *The permuton limit of random recursive separable
  permutations*, arXiv:2306.04278 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace ProbabilityTheory

/-! ### 1. Finite-Sample Separability, Binomial Descent Law, and Fourth-Moment Bound -/

private def pIcc (t : ℝ) : I := Set.projIcc 0 1 zero_le_one t

private lemma pIcc_coe_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (pIcc t : ℝ) = t := by
  dsimp [pIcc]; rw [Set.coe_projIcc, min_eq_right h1, max_eq_right h0]

private lemma pIcc_coe_val (x : I) : pIcc (x : ℝ) = x :=
    Subtype.ext (pIcc_coe_of_mem x.property.1 x.property.2)

private lemma pIcc_zero : pIcc 0 = 0 := Subtype.ext (pIcc_coe_of_mem le_rfl zero_le_one)

private lemma continuous_pIcc : Continuous pIcc := continuous_projIcc (h := zero_le_one)

private lemma sInf_Icc_eq_of_subset {e : C(I, ℝ)} {a b u v z : I}
    (huv : u ≤ v) (hau : a ≤ u) (hvb : v ≤ b) (hzu : u ≤ z) (hzv : z ≤ v)
    (hz : e z = sInf (e '' Set.Icc a b)) : sInf (e '' Set.Icc u v) = sInf (e '' Set.Icc a b) :=
  le_antisymm (hz ▸ csInf_le (isCompact_Icc.image e.continuous).bddBelow ⟨z, ⟨hzu, hzv⟩, rfl⟩)
    (csInf_le_csInf (isCompact_Icc.image e.continuous).bddBelow ((nonempty_Icc.mpr huv).image e)
      (Set.image_mono (Set.Icc_subset_Icc hau hvb)))

private lemma apply_ne_of_disjoint_Ioo {e : C(I, ℝ)} (he : IsGoodExcursionPath e)
    {a₁ b₁ a₂ b₂ m₁ m₂ : I} (hb₁a₂ : b₁ ≤ a₂)
    (hm₁ : m₁ ∈ Set.Ioo a₁ b₁) (hmin₁ : e m₁ = sInf (e '' Set.Icc a₁ b₁))
    (hm₂ : m₂ ∈ Set.Ioo a₂ b₂) (hmin₂ : e m₂ = sInf (e '' Set.Icc a₂ b₂)) : e m₁ ≠ e m₂ := by
  have hsub : ∀ {a b m : I} {r s : ℚ}, (a : ℝ) < r → (r : ℝ) < m → (m : ℝ) < s → (s : ℝ) < b →
      e m = sInf (e '' Set.Icc a b) →
      sInf (e '' Set.Icc (pIcc (r : ℝ)) (pIcc (s : ℝ))) = sInf (e '' Set.Icc a b) := by
    intro a b m r s har hrm hms hsb hmin
    have hr : (pIcc (r : ℝ) : ℝ) = r :=
      pIcc_coe_of_mem (a.property.1.trans har.le) ((hrm.le.trans hms.le).trans
          (hsb.le.trans b.property.2))
    have hs : (pIcc (s : ℝ) : ℝ) = s :=
      pIcc_coe_of_mem ((a.property.1.trans har.le).trans (hrm.le.trans hms.le))
          (hsb.le.trans b.property.2)
    refine sInf_Icc_eq_of_subset ?_ ?_ ?_ ?_ ?_ hmin <;>
      simp [Subtype.coe_le_coe.symm, hr, hs, hrm.le.trans hms.le, har.le, hsb.le, hrm.le, hms.le]
  obtain ⟨r₁, hr₁a, hr₁m⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr hm₁.1)
  obtain ⟨s₁, hs₁m, hs₁b⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr hm₁.2)
  obtain ⟨r₂, hr₂a, hr₂m⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr hm₂.1)
  obtain ⟨s₂, hs₂m, hs₂b⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr hm₂.2)
  exact fun heq ↦ ((isGoodExcursionPath_iff e).mp he).2.2.2.2 r₁ s₁ r₂ s₂
    (by exact_mod_cast a₁.property.1.trans_lt hr₁a) (by exact_mod_cast hr₁m.le.trans hs₁m.le)
    (by exact_mod_cast hs₁b.trans ((Subtype.coe_le_coe.mpr hb₁a₂).trans_lt hr₂a))
    (by exact_mod_cast hr₂m.le.trans hs₂m.le) (by exact_mod_cast hs₂b.trans_le b₂.property.2)
    ((hsub hr₁a hr₁m hs₁m hs₁b hmin₁).trans
      ((hmin₁.symm.trans (heq.trans hmin₂)).trans (hsub hr₂a hr₂m hs₂m hs₂b hmin₂).symm))

private def cartesianSignedTree : (k : ℕ) → (Fin k → ℝ) → (Fin k → Bool) → SignedBinTree
  | 0, _, _ => .leaf
  | k + 1, v, s =>
      let r := (Finset.univ.exists_min_image v Finset.univ_nonempty).choose
      .node 0 (s r)
        (cartesianSignedTree r.val (fun i ↦ v ⟨i.val, by omega⟩) (fun i ↦ s ⟨i.val, by omega⟩))
        (cartesianSignedTree (k - r.val) (fun i ↦ v ⟨r.val + 1 + i.val, by omega⟩)
          (fun i ↦ s ⟨r.val + 1 + i.val, by omega⟩))
termination_by k => k
decreasing_by all_goals omega

private lemma leafCount_cartesianSignedTree : ∀ (k : ℕ) (v : Fin k → ℝ) (s : Fin k → Bool),
    (cartesianSignedTree k v s).leafCount = k + 1 := by
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
    intro v s; cases k with
    | zero => simp [cartesianSignedTree, SignedBinTree.leafCount_leaf]
    | succ k =>
        let r := (Finset.univ.exists_min_image v Finset.univ_nonempty).choose
        rw [cartesianSignedTree, SignedBinTree.leafCount_node, ih r.val r.isLt,
          ih (k - r.val) (by omega)]; omega

private lemma minusCount_cartesianSignedTree : ∀ (k : ℕ) (v : Fin k → ℝ) (s : Fin k → Bool),
    (cartesianSignedTree k v s).minusCount = ∑ j : Fin k, if s j then 0 else 1 := by
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
    intro v s; cases k with
    | zero => simp [cartesianSignedTree, SignedBinTree.minusCount_leaf]
    | succ k =>
        rw [cartesianSignedTree, SignedBinTree.minusCount_node]
        set r := (Finset.univ.exists_min_image v Finset.univ_nonempty).choose
        rw [ih r.val r.isLt, ih (k - r.val) (by omega),
          show ∑ j : Fin (k + 1), (if s j then 0 else 1) =
              ∑ i : Fin ((r.val + 1) + (k - r.val)), if s ⟨i.val, by omega⟩ then 0 else 1 from
            Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl,
          Fin.sum_univ_add, Fin.sum_univ_castSucc,
          show (if s ⟨(Fin.castAdd (k - r.val) (Fin.last r.val)).val, by omega⟩
              then (0 : ℕ) else 1) = if s r then 0 else 1 from
            congrArg (fun u : Fin (k + 1) ↦ if s u then 0 else 1) (Fin.ext (by simp))]
        dsimp only [Fin.val_castAdd, Fin.val_castSucc, Fin.val_natAdd, r]; omega

private lemma evalPerm_cartesianSignedTree_lt_iff :
    ∀ (k : ℕ) (v : Fin k → ℝ) (s : Fin k → Bool) (R : Fin (k + 1) → Fin (k + 1) → Prop),
      (∀ (a b : Fin (k + 1)) (j : Fin k), a.val ≤ j.val → j.val < b.val →
        (∀ l : Fin k, a.val ≤ l.val → l.val < b.val → v j ≤ v l) →
        ((R a b ↔ s j = true) ∧ (R b a ↔ s j = false))) →
      ∀ (a b : Fin (k + 1)), a ≠ b →
        ((cartesianSignedTree k v s).evalPerm.perm
          (a.cast ((cartesianSignedTree k v s).size_evalPerm.trans
            (leafCount_cartesianSignedTree k v s)).symm) <
        (cartesianSignedTree k v s).evalPerm.perm
          (b.cast ((cartesianSignedTree k v s).size_evalPerm.trans
            (leafCount_cartesianSignedTree k v s)).symm) ↔ R a b) := by
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
    intro v s R hR a b hab; cases k with
    | zero => exact absurd (Fin.ext (by omega : a.val = b.val)) hab
    | succ k =>
        let r := (Finset.univ.exists_min_image v Finset.univ_nonempty).choose
        have hr_min : ∀ l : Fin (k + 1), v r ≤ v l := fun l ↦
          (Finset.univ.exists_min_image v Finset.univ_nonempty).choose_spec.2 l (Finset.mem_univ l)
        let vL : Fin r.val → ℝ := fun i ↦ v ⟨i.val, by omega⟩
        let sL : Fin r.val → Bool := fun i ↦ s ⟨i.val, by omega⟩
        let vR : Fin (k - r.val) → ℝ := fun i ↦ v ⟨r.val + 1 + i.val, by omega⟩
        let sR : Fin (k - r.val) → Bool := fun i ↦ s ⟨r.val + 1 + i.val, by omega⟩
        let TL := cartesianSignedTree r.val vL sL; let TR := cartesianSignedTree (k - r.val) vR sR
        have hszL := TL.size_evalPerm.trans (leafCount_cartesianSignedTree r.val vL sL)
        have hszR := TR.size_evalPerm.trans (leafCount_cartesianSignedTree (k - r.val) vR sR)
        have hval_T : ∀ x : Fin (k + 2),
            ((cartesianSignedTree (k + 1) v s).evalPerm.perm
              (x.cast ((cartesianSignedTree (k + 1) v s).size_evalPerm.trans
                (leafCount_cartesianSignedTree (k + 1) v s)).symm)).val =
            if hx : x.val < r.val + 1 then (if s r then 0 else k - r.val + 1) +
                (TL.evalPerm.perm ((⟨x.val, hx⟩ : Fin (r.val + 1)).cast hszL.symm)).val
            else (if s r then r.val + 1 else 0) + (TR.evalPerm.perm
                ((⟨x.val - (r.val + 1), by omega⟩ : Fin (k - r.val + 1)).cast hszR.symm)).val :=
          fun x ↦ by
            have hc : ∀ {p q : PatternPerm} (hpq : p = q) (u : Fin p.size),
                (p.perm u).val = (q.perm (u.cast (congrArg PatternPerm.size hpq))).val :=
              fun hpq _ ↦ hpq ▸ rfl
            have ht : cartesianSignedTree (k + 1) v s = .node 0 (s r) TL TR :=
              by rw [cartesianSignedTree]
            cases hs : s r
            · rw [hc (by rw [ht, hs, SignedBinTree.evalPerm_node_false]),
                PatternPerm.val_perm_skewSum]
              simp only [Fin.val_cast, hszL, hszR, Bool.false_eq_true, ↓reduceIte, zero_add]
              split_ifs
              · rw [Nat.add_comm]; rfl
              · rfl
            · rw [hc (by rw [ht, hs, SignedBinTree.evalPerm_node_true]),
                PatternPerm.val_perm_directSum]
              simp only [Fin.val_cast, hszL, ↓reduceIte, zero_add]; split_ifs <;> rfl
        have hL_lt : ∀ (x : Fin (k + 2)) (hx : x.val < r.val + 1),
            (TL.evalPerm.perm ((⟨x.val, hx⟩ : Fin (r.val + 1)).cast hszL.symm)).val < r.val + 1 :=
          fun _ _ ↦ (TL.evalPerm.perm _).isLt.trans_eq hszL
        have hR_lt : ∀ (y : Fin (k + 2)) (hy : ¬ y.val < r.val + 1),
            (TR.evalPerm.perm ((⟨y.val - (r.val + 1), by omega⟩ :
              Fin (k - r.val + 1)).cast hszR.symm)).val < k - r.val + 1 :=
          fun _ _ ↦ (TR.evalPerm.perm _).isLt.trans_eq hszR
        rw [Fin.lt_def, hval_T a, hval_T b]
        by_cases ha : a.val < r.val + 1 <;> by_cases hb : b.val < r.val + 1
        · simp only [ha, hb, ↓reduceDIte, Nat.add_lt_add_iff_left, ← Fin.lt_def]
          exact ih r.val r.isLt vL sL (fun x y ↦ R ⟨x.val, by omega⟩ ⟨y.val, by omega⟩)
            (fun _ _ j hxj hjy hmin ↦ hR _ _ ⟨j.val, by omega⟩ hxj hjy fun l hxl hly ↦
              hmin ⟨l.val, by dsimp at hxl hly; omega⟩ hxl hly)
            ⟨a.val, ha⟩ ⟨b.val, hb⟩ fun h ↦ hab (Fin.ext (by simpa using congrArg Fin.val h))
        · simp only [ha, hb, ↓reduceDIte]
          have hc := (hR a b r (by omega) (by omega) fun l _ _ ↦ hr_min l).1
          have := hL_lt a ha; have := hR_lt b hb; cases hs : s r <;> simp [hs, hc] <;> omega
        · simp only [ha, hb, ↓reduceDIte]
          have hc := (hR b a r (by omega) (by omega) fun l _ _ ↦ hr_min l).2
          have := hR_lt a ha; have := hL_lt b hb; cases hs : s r <;> simp [hs, hc] <;> omega
        · simp only [ha, hb, ↓reduceDIte, Nat.add_lt_add_iff_left, ← Fin.lt_def]
          have hih := ih (k - r.val) (by omega) vR sR
            (fun x y ↦ R ⟨r.val + 1 + x.val, by omega⟩ ⟨r.val + 1 + y.val, by omega⟩)
            (fun _ _ j hxj hjy hmin ↦ hR _ _ ⟨r.val + 1 + j.val, by omega⟩ (by dsimp; omega)
              (by dsimp; omega) fun l hxl hly ↦ by
                dsimp at hxl hly; convert hmin ⟨l.val - (r.val + 1), by omega⟩ (by dsimp; omega)
                  (by dsimp; omega) using 2; ext; dsimp; omega)
            ⟨a.val - (r.val + 1), by omega⟩ ⟨b.val - (r.val + 1), by omega⟩ fun h ↦
              hab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          have ha' : (⟨r.val + 1 + (a.val - (r.val + 1)), by omega⟩ : Fin (k + 2)) = a :=
            Fin.ext (by dsimp; omega)
          have hb' : (⟨r.val + 1 + (b.val - (r.val + 1)), by omega⟩ : Fin (k + 2)) = b :=
            Fin.ext (by dsimp; omega)
          simpa only [ha', hb'] using hih

private lemma exists_gap_mem_Icc {m : ℕ} {X : Fin (m + 1) → I} (_hX : StrictMono X)
    {a b : Fin (m + 1)} (hab : a < b) {t : I} (ht : t ∈ Set.Icc (X a) (X b)) :
    ∃ l : Fin m, a.val ≤ l.val ∧ l.val < b.val ∧ t ∈ Set.Icc (X l.castSucc) (X l.succ) := by
  let S := (Finset.univ : Finset (Fin m)).filter fun l ↦
    a.val ≤ l.val ∧ l.val < b.val ∧ X l.castSucc ≤ t
  have ha_mem : (⟨a.val, by rw [Fin.lt_def] at hab; omega⟩ : Fin m) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, Fin.lt_def.mp hab,
      show X ⟨a.val, _⟩ ≤ t from ht.1⟩
  obtain ⟨l, hlS, hl_max⟩ := S.exists_max_image (fun l : Fin m ↦ l.val) ⟨_, ha_mem⟩
  obtain ⟨hal, hlb, hlt_l⟩ := (Finset.mem_filter.mp hlS).2
  refine ⟨l, hal, hlb, hlt_l, ?_⟩
  by_cases hlt1 : l.val + 1 < b.val
  · by_contra hgt; push Not at hgt
    let l' : Fin m := ⟨l.val + 1, by have := b.isLt; omega⟩
    have hle_t : X l'.castSucc ≤ t := by change X ⟨l.val + 1, _⟩ ≤ t; exact hgt.le
    have := hl_max l' (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by dsimp [l']; omega, hlt1, hle_t⟩)
    dsimp [l'] at this; omega
  · exact (Fin.ext (by dsimp; omega) : b = l.succ) ▸ ht.2

private lemma sorted_brownianSeparableRel_min_rule {m : ℕ} {e : C(I, ℝ)}
    (he : IsGoodExcursionPath e) (S : ℕ → Bool) {X : Fin (m + 1) → I} (hX : StrictMono X)
    (hm : ∀ j : Fin m, intervalArgmin e (X j.castSucc) (X j.succ) ∈
      Set.Ioo (X j.castSucc) (X j.succ))
    (hu : ∀ j : Fin m, ∀ t ∈ Set.Icc (X j.castSucc) (X j.succ),
      e t = sInf (e '' Set.Icc (X j.castSucc) (X j.succ)) →
        t = intervalArgmin e (X j.castSucc) (X j.succ))
    (a b : Fin (m + 1)) (j : Fin m) (haj : a.val ≤ j.val) (hjb : j.val < b.val)
    (hmin : ∀ l : Fin m, a.val ≤ l.val → l.val < b.val →
      e (intervalArgmin e (X j.castSucc) (X j.succ)) ≤
        e (intervalArgmin e (X l.castSucc) (X l.succ))) :
    (brownianSeparableRel e S (X a : ℝ) (X b : ℝ) ↔
        S (excursionMinIdx e (X j.castSucc) (X j.succ)) = true) ∧
      (brownianSeparableRel e S (X b : ℝ) (X a : ℝ) ↔
        S (excursionMinIdx e (X j.castSucc) (X j.succ)) = false) := by
  have hab : a < b := Fin.lt_def.mpr (lt_of_le_of_lt haj hjb)
  have hXab : X a < X b := hX hab; let mj := intervalArgmin e (X j.castSucc) (X j.succ)
  have hmj_ab : mj ∈ Set.Ioo (X a) (X b) :=
    ⟨lt_of_le_of_lt (hX.monotone (Fin.le_def.mpr haj)) (hm j).1,
      lt_of_lt_of_le (hm j).2 (hX.monotone (Fin.le_def.mpr (by dsimp; omega)))⟩
  have hv_inj : ∀ l : Fin m, l ≠ j → e mj ≠ e (intervalArgmin e (X l.castSucc) (X l.succ)) := by
    intro l hlj; rcases lt_or_gt_of_ne hlj with hlt | hgt
    · exact (apply_ne_of_disjoint_Ioo he (hX.monotone (Fin.succ_le_castSucc_iff.mpr hlt))
        (hm l) (apply_intervalArgmin_eq_sInf e (hX (Fin.castSucc_lt_succ (i := l))).le)
        (hm j) (apply_intervalArgmin_eq_sInf e (hX (Fin.castSucc_lt_succ (i := j))).le)).symm
    · exact apply_ne_of_disjoint_Ioo he (hX.monotone (Fin.succ_le_castSucc_iff.mpr hgt))
        (hm j) (apply_intervalArgmin_eq_sInf e (hX (Fin.castSucc_lt_succ (i := j))).le)
        (hm l) (apply_intervalArgmin_eq_sInf e (hX (Fin.castSucc_lt_succ (i := l))).le)
  have hsInf_ab : sInf (e '' Set.Icc (X a) (X b)) = e mj := le_antisymm
    (csInf_le (isCompact_Icc.image e.continuous).bddBelow ⟨mj, ⟨hmj_ab.1.le, hmj_ab.2.le⟩, rfl⟩)
    (le_csInf ((nonempty_Icc.mpr hXab.le).image e) fun _ ⟨t, ht, hte⟩ ↦ by
      obtain ⟨l, hal, hlb, htl⟩ := exists_gap_mem_Icc hX hab ht
      exact hte ▸ (hmin l hal hlb).trans
        (apply_intervalArgmin_le e (hX (Fin.castSucc_lt_succ (i := l))).le htl))
  have huniq_ab : ∀ t ∈ Set.Icc (X a) (X b), e t = sInf (e '' Set.Icc (X a) (X b)) → t = mj :=
    fun t ht het ↦ by
      obtain ⟨l, hal, hlb, htl⟩ := exists_gap_mem_Icc hX hab ht
      have hlj : l = j := by_contra fun hne ↦ hv_inj l hne (le_antisymm (hmin l hal hlb)
        ((apply_intervalArgmin_le e (hX (Fin.castSucc_lt_succ (i := l))).le htl).trans_eq
          (het.trans hsInf_ab)))
      subst hlj; exact hu l t htl ((het.trans hsInf_ab).trans
        (apply_intervalArgmin_eq_sInf e (hX (Fin.castSucc_lt_succ (i := l))).le))
  have harg_ab : intervalArgmin e (X a) (X b) = mj :=
    huniq_ab _ (intervalArgmin_mem_Icc e hXab.le) (apply_intervalArgmin_eq_sInf e hXab.le)
  have hX_j := (hX (Fin.castSucc_lt_succ (i := j))).le
  have hidx_ab : excursionMinIdx e (X a) (X b) = excursionMinIdx e (X j.castSucc) (X j.succ) := by
    rw [excursionMinIdx_def, excursionMinIdx_def, min_eq_left hXab.le, max_eq_right hXab.le,
      min_eq_left hX_j, max_eq_right hX_j, harg_ab]
  have hidx_ba : excursionMinIdx e (X b) (X a) = excursionMinIdx e (X j.castSucc) (X j.succ) := by
    rw [excursionMinIdx_def, min_comm (X b) (X a), max_comm (X b) (X a), ← excursionMinIdx_def,
      hidx_ab]
  constructor <;> rw [brownianSeparableRel_coe_iff]
  · simp only [min_eq_left hXab.le, max_eq_right hXab.le, harg_ab, hmj_ab, true_and, hXab,
      hXab.not_gt, false_and, or_false, hidx_ab]
    exact ⟨fun h ↦ h.2.2, fun hs ↦ ⟨hXab.ne, huniq_ab, hs⟩⟩
  · simp only [min_eq_right hXab.le, max_eq_left hXab.le, harg_ab, hmj_ab, true_and, hXab.not_gt,
      false_and, hXab, false_or, hidx_ba]
    exact ⟨fun h ↦ h.2.2, fun hs ↦ ⟨hXab.ne', huniq_ab, hs⟩⟩

private lemma inducedPatternPerm_eq_cartesianSignedTree {m : ℕ} {e : C(I, ℝ)}
    (he : IsGoodExcursionPath e) (S : ℕ → Bool) {x : Fin (m + 1) → ℝ} {φ : ℝ → ℝ}
    (hx_Ioo : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1)
    (hx_inj : Function.Injective x) (hφ_inj : Function.Injective (φ ∘ x))
    (hmin_pair : ∀ i j : Fin (m + 1), i ≠ j →
      let u := pIcc (min (x i) (x j)); let v := pIcc (max (x i) (x j))
      intervalArgmin e u v ∈ Set.Ioo u v ∧
        ∀ t ∈ Set.Icc u v, e t = sInf (e '' Set.Icc u v) → t = intervalArgmin e u v)
    (hrel_iff : ∀ i j : Fin (m + 1), i ≠ j →
      (brownianSeparableRel e S (x i) (x j) ↔ φ (x i) < φ (x j))) :
    let τ := Tuple.sort x; let X : Fin (m + 1) → I := fun i ↦ pIcc (x (τ i))
    Function.Injective (fun j : Fin m ↦ excursionMinIdx e (X j.castSucc) (X j.succ)) ∧
      inducedPatternPerm (Nat.succ_pos m) (fun i ↦ (x i, φ (x i))) = (cartesianSignedTree m
        (fun j ↦ e (intervalArgmin e (X j.castSucc) (X j.succ)))
        (fun j ↦ S (excursionMinIdx e (X j.castSucc) (X j.succ)))).evalPerm := by
  intro τ X
  have hmono_x : StrictMono (x ∘ τ) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx_inj.comp τ.injective)
  have hX_coe : ∀ i, (X i : ℝ) = x (τ i) :=
    fun i ↦ pIcc_coe_of_mem (hx_Ioo (τ i)).1.le (hx_Ioo (τ i)).2.le
  have hX_mono : StrictMono X :=
    fun a b hab ↦ Subtype.coe_lt_coe.mp (by rw [hX_coe, hX_coe]; exact hmono_x hab)
  have hgap : ∀ j : Fin m, intervalArgmin e (X j.castSucc) (X j.succ) ∈
      Set.Ioo (X j.castSucc) (X j.succ) ∧ ∀ t ∈ Set.Icc (X j.castSucc) (X j.succ),
      e t = sInf (e '' Set.Icc (X j.castSucc) (X j.succ)) →
      t = intervalArgmin e (X j.castSucc) (X j.succ) := fun j ↦ by
    have hlt := hmono_x (Fin.castSucc_lt_succ (i := j))
    have hp := hmin_pair (τ j.castSucc) (τ j.succ)
      (τ.injective.ne (Fin.castSucc_lt_succ (i := j)).ne)
    change intervalArgmin e (X j.castSucc) (X j.succ) ∈ _ ∧ _
    dsimp only [Function.comp_apply] at hlt; rwa [min_eq_left hlt.le, max_eq_right hlt.le] at hp
  let T := cartesianSignedTree m (fun j ↦ e (intervalArgmin e (X j.castSucc) (X j.succ)))
    (fun j ↦ S (excursionMinIdx e (X j.castSucc) (X j.succ)))
  refine ⟨excursionMinIdx_injOn_strictMono he hX_mono (fun j ↦ (hgap j).1), ?_⟩
  rw [inducedPatternPerm_eq_iff_of_isDistinctCoords (Nat.succ_pos m)
    ((isDistinctCoords_def _).mpr ⟨hx_inj, hφ_inj⟩)
    (T.size_evalPerm.trans (leafCount_cartesianSignedTree m _ _))]
  refine ⟨τ, hmono_x, fun a b ↦ ?_⟩
  by_cases hab : a = b
  · subst hab; simp
  · rw [evalPerm_cartesianSignedTree_lt_iff m _ _
      (fun u v ↦ brownianSeparableRel e S (X u : ℝ) (X v : ℝ))
      (sorted_brownianSeparableRel_min_rule he S hX_mono (fun j ↦ (hgap j).1)
        (fun j ↦ (hgap j).2)) a b hab, hX_coe, hX_coe]
    exact hrel_iff (τ a) (τ b) (τ.injective.ne hab)

private lemma ae_pi_pair_of_ae_prod {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (k : ℕ) {p : α → α → Prop} (hp : ∀ᵐ q ∂(μ.prod μ), p q.1 q.2) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin k ↦ μ), ∀ i j : Fin k, i ≠ j → p (x i) (x j) := by
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ hne ↦ absurd hij hne
  · have hmp : MeasurePreserving (fun x : Fin k → α ↦ (x i, x j))
        (Measure.pi fun _ : Fin k ↦ μ) (μ.prod μ) :=
      ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), by
        rw [← Measure.infinitePi_eq_pi]; exact Measure.infinitePi_map_eval_prod hij⟩
    filter_upwards [hmp.quasiMeasurePreserving.ae hp] with x hx _ using hx

private lemma ae_pair_ne_orderLevelFun {e : C(I, ℝ)} {S : ℕ → Bool}
    (hint : ∀ᵐ q ∂(unitUniformMeasure.prod unitUniformMeasure),
      let x := pIcc (min q.1 q.2); let y := pIcc (max q.1 q.2)
      x < y ∧ intervalArgmin e x y ∈ Set.Ioo x y ∧
        ∀ t ∈ Set.Icc x y, e t = sInf (e '' Set.Icc x y) → t = intervalArgmin e x y)
    (hR : IsAEContinuumTotalOrder (brownianSeparableRel e S)) :
    let φ := orderLevelFun (brownianSeparableRel e S)
    ∀ᵐ q ∂(unitUniformMeasure.prod unitUniformMeasure), q.1 ≠ q.2 ∧ φ q.1 ≠ φ q.2 := by
  have hφ : Measurable (orderLevelFun (brownianSeparableRel e S)) :=
    measurable_orderLevelFun hR.measurableSet
  have hne_u : ∀ᵐ q : ℝ × ℝ ∂(unitUniformMeasure.prod unitUniformMeasure), q.1 ≠ q.2 := by
    filter_upwards [hint] with q hq heq; exact hq.1.ne (by rw [heq, min_self, max_self])
  have hne_φ : ∀ᵐ q : ℝ × ℝ ∂(unitUniformMeasure.prod unitUniformMeasure),
      orderLevelFun (brownianSeparableRel e S) q.1 ≠
        orderLevelFun (brownianSeparableRel e S) q.2 :=
    (MeasurePreserving.prod ⟨hφ, map_orderLevelFun_eq_unitUniformMeasure hR⟩
      ⟨hφ, map_orderLevelFun_eq_unitUniformMeasure hR⟩).quasiMeasurePreserving.ae hne_u
  exact hne_u.and hne_φ

/-- On the almost-sure continuum total order event, `sampledPermLaw` of
`brownianSeparablePermuton e S` equals the pushforward of `unitUniformMeasure^{\otimes k}` along
`x ↦ inducedPatternPerm hk (fun i ↦ (x i, orderLevelFun (brownianSeparableRel e S) (x i)))`. -/
theorem sampledPermLaw_brownianSeparablePermuton_eq_map {k : ℕ} (hk : 0 < k)
    {e : C(I, ℝ)} {S : ℕ → Bool} (hR : IsAEContinuumTotalOrder (brownianSeparableRel e S)) :
    (brownianSeparablePermuton e S).sampledPermLaw k hk =
      (Measure.pi fun _ : Fin k ↦ unitUniformMeasure).map
        (inducedPatternPerm hk ∘
          fun x i ↦ (x i, orderLevelFun (brownianSeparableRel e S) (x i))) := by
  have hφ := measurable_orderLevelFun hR.measurableSet
  have htu : Measurable (fun x : Fin k → ℝ ↦
      fun i ↦ (x i, orderLevelFun (brownianSeparableRel e S) (x i))) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).prodMk (hφ.comp (measurable_pi_apply i))
  rw [Permuton.sampledPermLaw_def,
    toMeasure_brownianSeparablePermuton_of_isAEContinuumTotalOrder hR]
  simp_rw [graphMeasure_def]
  have hpi : (Measure.pi fun _ : Fin k ↦
      unitUniformMeasure.map fun x ↦ (x, orderLevelFun (brownianSeparableRel e S) x)) =
      (Measure.pi fun _ : Fin k ↦ unitUniformMeasure).map
        (fun x i ↦ (x i, orderLevelFun (brownianSeparableRel e S) (x i))) :=
    (Measure.pi_map_pi (μ := fun _ : Fin k ↦ unitUniformMeasure)
      fun _ ↦ (measurable_id.prodMk hφ).aemeasurable).symm
  rw [hpi, Measure.map_map (measurable_inducedPatternPerm hk) htu]

private lemma ae_slice_cartesian_brownianSeparable {m : ℕ} {e : C(I, ℝ)}
    (he : IsGoodExcursionPath e)
    (hint : ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure),
      let x := pIcc (min p.1 p.2); let y := pIcc (max p.1 p.2)
      x < y ∧ intervalArgmin e x y ∈ Set.Ioo x y ∧
        ∀ t ∈ Set.Icc x y, e t = sInf (e '' Set.Icc x y) → t = intervalArgmin e x y)
    (S : ℕ → Bool) (hR : IsAEContinuumTotalOrder (brownianSeparableRel e S)) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin (m + 1) ↦ unitUniformMeasure),
      Function.Injective x ∧
      let τ := Tuple.sort x; let X : Fin (m + 1) → I := fun i ↦ pIcc (x (τ i))
      let idx : Fin m → ℕ := fun j ↦ excursionMinIdx e (X j.castSucc) (X j.succ)
      Function.Injective idx ∧
      (inducedPatternPerm (Nat.succ_pos m)
        (fun i ↦ (x i, orderLevelFun (brownianSeparableRel e S) (x i)))).IsSeparablePerm ∧
      (inducedPatternPerm (Nat.succ_pos m)
        (fun i ↦ (x i, orderLevelFun (brownianSeparableRel e S) (x i)))).des =
        ∑ j : Fin m, if S (idx j) then 0 else 1 := by
  let φ := orderLevelFun (brownianSeparableRel e S)
  let P : ℝ → ℝ → Prop := fun u v ↦ (u ≠ v ∧ φ u ≠ φ v) ∧
    (let x' := pIcc (min u v); let y' := pIcc (max u v)
     x' < y' ∧ intervalArgmin e x' y' ∈ Set.Ioo x' y' ∧
       ∀ t ∈ Set.Icc x' y', e t = sInf (e '' Set.Icc x' y') → t = intervalArgmin e x' y') ∧
    (brownianSeparableRel e S u v ↔ φ u < φ v)
  have hpair_prod : ∀ᵐ q : ℝ × ℝ ∂(unitUniformMeasure.prod unitUniformMeasure), P q.1 q.2 :=
    (ae_pair_ne_orderLevelFun hint hR).and (hint.and (ae_rel_iff_orderLevelFun_lt hR))
  filter_upwards [ae_all_iff.mpr fun _ : Fin (m + 1) ↦
      Measure.tendsto_eval_ae_ae.eventually ae_mem_Ioo_unitUniformMeasure,
    ae_pi_pair_of_ae_prod (m + 1) (p := P) hpair_prod] with x hx_Ioo hpair
  obtain ⟨hidx_inj, hind⟩ := inducedPatternPerm_eq_cartesianSignedTree he S hx_Ioo
    (fun i j hij ↦ by by_contra hne; exact (hpair i j hne).1.1 hij)
    (fun i j hij ↦ by by_contra hne; exact (hpair i j hne).1.2 hij)
    (fun i j hij ↦ ⟨(hpair i j hij).2.1.2.1, (hpair i j hij).2.1.2.2⟩)
    (fun i j hij ↦ (hpair i j hij).2.2)
  exact ⟨fun i j hij ↦ by by_contra hne; exact (hpair i j hne).1.1 hij, hidx_inj,
    hind ▸ SignedBinTree.isSeparablePerm_evalPerm _,
    by rw [hind, SignedBinTree.des_evalPerm, minusCount_cartesianSignedTree]⟩

/-- **Almost-sure Cartesian sample properties for `brownianSeparableRel`**: for
`brownianSeparableProductMeasure p`-almost every `(e, S)`, `brownianSeparableRel e S` is an
almost-everywhere continuum total order and for Lebesgue-a.e. `x : Fin (m + 1) → I`, coordinates
and `orderLevelFun` values are injective, `orderLevelFun` strictly represents
`brownianSeparableRel e S` off the diagonal, and the induced permutation is separable. -/
theorem ae_cartesian_inducedPatternPerm_brownianSeparable (p : unitInterval) (m : ℕ) :
    ∀ᵐ ω ∂(brownianSeparableProductMeasure p),
      ∃ _ : IsAEContinuumTotalOrder (brownianSeparableRel ω.1 ω.2),
        ∀ᵐ (x : Fin (m + 1) → I) ∂(Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure I)),
          Function.Injective x ∧
          Function.Injective (fun i ↦ orderLevelFun (brownianSeparableRel ω.1 ω.2) (x i : ℝ)) ∧
          (∀ i j : Fin (m + 1), i ≠ j →
            (brownianSeparableRel ω.1 ω.2 (x i : ℝ) (x j : ℝ) ↔
              orderLevelFun (brownianSeparableRel ω.1 ω.2) (x i : ℝ) <
                orderLevelFun (brownianSeparableRel ω.1 ω.2) (x j : ℝ))) ∧
          (inducedPatternPerm (Nat.succ_pos m) fun i ↦
            ((x i : ℝ),
              orderLevelFun (brownianSeparableRel ω.1 ω.2) (x i : ℝ))).IsSeparablePerm := by
  have hfst : MeasureTheory.QuasiMeasurePreserving Prod.fst (brownianSeparableProductMeasure p)
      (vervaatExcursionMeasure : Measure C(I, ℝ)) := by
    rw [brownianSeparableProductMeasure_def]; exact Measure.quasiMeasurePreserving_fst
  filter_upwards [hfst.ae ae_isGoodExcursionPath_stdBrownianExcursion,
    hfst.ae ae_interior_min_stdBrownianExcursion,
    hfst.ae ae_isAEContinuumTotalOrder_brownianSeparableRel] with ω he hint hR_all
  have hR := hR_all ω.2; refine ⟨hR, ?_⟩
  let φ := orderLevelFun (brownianSeparableRel ω.1 ω.2)
  have hcoem : Measurable (fun x : Fin (m + 1) → I ↦ fun i ↦ (x i : ℝ)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_subtypeVal.comp (measurable_pi_apply i)
  have hcoe_map : (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure I)).map
      (fun x : Fin (m + 1) → I ↦ fun i ↦ (x i : ℝ)) =
      Measure.pi fun _ : Fin (m + 1) ↦ unitUniformMeasure := by
    have h1 : (volume : Measure I).map (Subtype.val : I → ℝ) = unitUniformMeasure :=
      unitInterval.measurePreserving_subtypeVal.map_eq.trans unitUniformMeasure_def.symm
    simpa only [h1] using Measure.pi_map_pi (μ := fun _ : Fin (m + 1) ↦ (volume : Measure I))
      (fun _ ↦ measurable_subtypeVal.aemeasurable)
  have hmp_I : MeasurePreserving (fun x : Fin (m + 1) → I ↦ fun i ↦ (x i : ℝ))
      (Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure I))
      (Measure.pi fun _ : Fin (m + 1) ↦ unitUniformMeasure) := ⟨hcoem, hcoe_map⟩
  let P : ℝ → ℝ → Prop := fun u v ↦ φ u ≠ φ v ∧ (brownianSeparableRel ω.1 ω.2 u v ↔ φ u < φ v)
  filter_upwards [hmp_I.quasiMeasurePreserving.ae
      (ae_slice_cartesian_brownianSeparable he hint ω.2 hR),
    hmp_I.quasiMeasurePreserving.ae (ae_pi_pair_of_ae_prod (m + 1) (p := P)
      (((ae_pair_ne_orderLevelFun hint hR).mono fun _ h ↦ h.2).and
        (ae_rel_iff_orderLevelFun_lt hR)))] with x ⟨hx_inj, _, hsep, _⟩ hpair
  refine ⟨fun a b hab ↦ hx_inj (Subtype.coe_inj.mpr hab),
    fun a b hab ↦ by by_contra hne; exact (hpair a b hne).1 hab,
    fun a b hab ↦ (hpair a b hab).2, hsep⟩

/-- **Quenched almost-sure separability of sampled permutations**: for every `p : unitInterval`
and `n ≥ 1`, for `brownianSeparableProductMeasure p`-almost every `(e, S)`, almost every
`n`-point permutation sampled from `brownianSeparablePermuton e S` is separable. -/
theorem ae_sampledPermLaw_isSeparablePerm_brownianSeparablePermuton (p : unitInterval)
    {n : ℕ} (hn : 0 < n) :
    ∀ᵐ ω ∂(brownianSeparableProductMeasure p),
      ∀ᵐ π ∂((brownianSeparablePermuton ω.1 ω.2).sampledPermLaw n hn), π.IsSeparablePerm := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hfst : MeasureTheory.QuasiMeasurePreserving Prod.fst (brownianSeparableProductMeasure p)
      (vervaatExcursionMeasure : Measure C(I, ℝ)) := by
    rw [brownianSeparableProductMeasure_def]; exact Measure.quasiMeasurePreserving_fst
  filter_upwards [hfst.ae ae_isGoodExcursionPath_stdBrownianExcursion,
    hfst.ae ae_interior_min_stdBrownianExcursion,
    hfst.ae ae_isAEContinuumTotalOrder_brownianSeparableRel] with ω he hint hR_all
  have hR := hR_all ω.2
  have htu : Measurable (fun x : Fin (m + 1) → ℝ ↦
      fun i ↦ (x i, orderLevelFun (brownianSeparableRel ω.1 ω.2) (x i))) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).prodMk
      ((measurable_orderLevelFun hR.measurableSet).comp (measurable_pi_apply i))
  rw [sampledPermLaw_brownianSeparablePermuton_eq_map hn hR,
    ae_map_iff ((measurable_inducedPatternPerm hn).comp htu).aemeasurable
      (Set.to_countable _).measurableSet]
  filter_upwards [ae_slice_cartesian_brownianSeparable he hint ω.2 hR] with x hx using hx.2.2.1

/-- **Annealed almost-sure separability of sampled permutations**: for every `p : unitInterval`
and `n ≥ 1`, almost every permutation under the annealed sample measure
`(brownianSeparableProductMeasure p).bind (sampledPermLaw n hn)` is separable. -/
theorem ae_bind_sampledPermLaw_isSeparablePerm_brownianSeparablePermuton (p : unitInterval)
    {n : ℕ} (hn : 0 < n) :
    ∀ᵐ π ∂((brownianSeparableProductMeasure p).bind fun ω ↦
      (brownianSeparablePermuton ω.1 ω.2).sampledPermLaw n hn), π.IsSeparablePerm := by
  rw [ae_iff]
  have hmeas : MeasurableSet {π : PatternPerm | ¬ π.IsSeparablePerm} :=
    (Set.to_countable _).measurableSet
  rw [Measure.bind_apply hmeas
    (measurable_sampledPermLaw_brownianSeparablePermuton hn).aemeasurable]
  refine (lintegral_eq_zero_iff ((Measure.measurable_coe hmeas).comp
    (measurable_sampledPermLaw_brownianSeparablePermuton hn))).mpr ?_
  filter_upwards [ae_sampledPermLaw_isSeparablePerm_brownianSeparablePermuton p hn] with ω hω
    using ae_iff.mp hω

private def falseCount {m : ℕ} (s : Fin m → Bool) : ℕ := ∑ j : Fin m, if s j then 0 else 1

private lemma falseCount_le {m : ℕ} (s : Fin m → Bool) : falseCount s ≤ m :=
  (Finset.sum_le_sum fun j _ ↦ show (if s j then 0 else 1) ≤ (1 : ℕ) by
    cases s j <;> simp).trans_eq (by simp)

private lemma falseCount_eq_card_filter {m : ℕ} (s : Fin m → Bool) :
    falseCount s = (Finset.univ.filter fun j : Fin m ↦ s j = false).card := by
  rw [falseCount, Finset.card_filter]; exact Finset.sum_congr rfl fun j _ ↦ by cases s j <;> rfl

private lemma measureReal_pi_bernoulli_singleton {m : ℕ} (p : unitInterval) (s : Fin m → Bool) :
    (Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false p).real {s} =
      ∏ j : Fin m, (if s j then (p : ℝ) else 1 - (p : ℝ)) := by
  rw [measureReal_def, show ({s} : Set (Fin m → Bool)) = Set.univ.pi fun j ↦ {s j} by
    ext t; simp [funext_iff], Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [← measureReal_def]; cases s j
  exacts [bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
    (by simp) (by simp), bernoulliMeasure_real_apply_of_mem_of_notMem p
      (measurableSet_singleton true) (by simp) (by simp)]

private lemma measureReal_pi_bernoulli_falseCount (m : ℕ) (p : unitInterval) (k : ℕ) :
    (Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false p).real
        {s : Fin m → Bool | falseCount s = k} =
      if k ≤ m then (m.choose k : ℝ) * (1 - (p : ℝ)) ^ k * (p : ℝ) ^ (m - k) else 0 := by
  let F := Finset.univ.filter fun s : Fin m → Bool ↦ falseCount s = k
  rw [show {s : Fin m → Bool | falseCount s = k} = ⋃ s ∈ F, ({s} : Set (Fin m → Bool)) by
      ext s; simp [F],
    measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      fun s _ ↦ measurableSet_singleton s]
  have hprod : ∀ s : Fin m → Bool, (∏ j : Fin m, if s j then (p : ℝ) else 1 - (p : ℝ)) =
      (1 - (p : ℝ)) ^ falseCount s * (p : ℝ) ^ (m - falseCount s) := fun s ↦ by
    let A := Finset.univ.filter fun j : Fin m ↦ s j = false
    rw [← Finset.union_compl A, Finset.prod_union disjoint_compl_right,
      Finset.prod_congr rfl fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ by
        have := (Finset.mem_filter.mp hj).2; simp_all,
      Finset.prod_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦
        absurd (Bool.eq_true_of_not_eq_false (by simpa [A] using hj)) h,
      Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin,
      ← falseCount_eq_card_filter]
  have hcard : F.card = m.choose k := by
    rw [show m.choose k = (Finset.univ : Finset (Fin m)).card.choose k by simp,
      ← Finset.card_powersetCard]
    refine Finset.card_bij (fun s _ ↦ Finset.univ.filter fun j : Fin m ↦ s j = false)
      (fun s hs ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        (falseCount_eq_card_filter s).symm.trans (Finset.mem_filter.mp hs).2⟩)
      (fun s₁ _ s₂ _ h ↦ funext fun j ↦ by
        have hj := Finset.ext_iff.mp h j; simp at hj
        cases hs₁ : s₁ j <;> cases hs₂ : s₂ j <;> simp_all)
      (fun A hA ↦ ⟨fun j ↦ !decide (j ∈ A), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [falseCount_eq_card_filter,
          show (Finset.univ.filter fun j : Fin m ↦ (!decide (j ∈ A)) = false) = A by ext; simp]
        exact (Finset.mem_powersetCard.mp hA).2⟩, by ext; simp⟩)
  rw [Finset.sum_congr rfl fun s hs ↦ by
      rw [measureReal_pi_bernoulli_singleton, hprod, (Finset.mem_filter.mp hs).2],
    Finset.sum_const, nsmul_eq_mul, hcard]
  split_ifs with hkm
  · ring
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hkm), Nat.cast_zero, zero_mul]

private lemma bernoulli_weighted_sum_cons {m : ℕ} (p : unitInterval)
    (f : (Fin (m + 1) → Bool) → ℝ) :
    (∑ s : Fin (m + 1) → Bool,
      (∏ j : Fin (m + 1), if s j then (p : ℝ) else 1 - (p : ℝ)) * f s) =
      (p : ℝ) * (∑ t : Fin m → Bool,
        (∏ j : Fin m, if t j then (p : ℝ) else 1 - (p : ℝ)) * f (Fin.cons true t)) +
      (1 - (p : ℝ)) * (∑ t : Fin m → Bool,
        (∏ j : Fin m, if t j then (p : ℝ) else 1 - (p : ℝ)) * f (Fin.cons false t)) := by
  let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
    ⟨fun q ↦ Fin.cons q.1 q.2, fun s ↦ (s 0, Fin.tail s),
      fun ⟨_, _⟩ ↦ by ext <;> simp, Fin.cons_self_tail⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    ↓reduceIte, Bool.false_eq_true, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma bernoulli_centered_moments (m : ℕ) (p : unitInterval) :
    (∑ s : Fin m → Bool, (∏ j : Fin m, if s j then (p : ℝ) else 1 - (p : ℝ))) = 1 ∧
    (∑ s : Fin m → Bool, (∏ j : Fin m, if s j then (p : ℝ) else 1 - (p : ℝ)) *
      ((falseCount s : ℝ) - (m : ℝ) * (1 - (p : ℝ)))) = 0 ∧
    (∑ s : Fin m → Bool, (∏ j : Fin m, if s j then (p : ℝ) else 1 - (p : ℝ)) *
      ((falseCount s : ℝ) - (m : ℝ) * (1 - (p : ℝ))) ^ 2) = (m : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ∧
    (∑ s : Fin m → Bool, (∏ j : Fin m, if s j then (p : ℝ) else 1 - (p : ℝ)) *
      ((falseCount s : ℝ) - (m : ℝ) * (1 - (p : ℝ))) ^ 4) ≤ 3 * (m : ℝ) ^ 2 := by
  induction m with
  | zero => dsimp [falseCount]; simp
  | succ m ih =>
      obtain ⟨ih0, ih1, ih2, ih4⟩ := ih
      let q : ℝ := 1 - (p : ℝ)
      let w : (Fin m → Bool) → ℝ := fun t ↦ ∏ j : Fin m, if t j then (p : ℝ) else 1 - (p : ℝ)
      let Z : (Fin m → Bool) → ℝ := fun t ↦ (falseCount t : ℝ) - (m : ℝ) * (1 - (p : ℝ))
      have hZ : ∀ (b : Bool) (t : Fin m → Bool),
          (falseCount (Fin.cons b t) : ℝ) - ((m + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) =
            Z t + (if b then -q else (p : ℝ)) := fun b t ↦ by
        cases b <;> simp [falseCount, Fin.sum_univ_succ, Z, q] <;> ring
      have hpq : (p : ℝ) + q = 1 := by dsimp [q]; ring
      have hp0 : 0 ≤ (p : ℝ) := p.property.1; have hq0 : 0 ≤ q := sub_nonneg.mpr p.property.2
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hc := bernoulli_weighted_sum_cons p (fun _ : Fin (m + 1) → Bool ↦ (1 : ℝ))
        simp only [mul_one] at hc; rw [hc]
        change (p : ℝ) * (∑ t, w t) + q * (∑ t, w t) = 1; rw [ih0]; dsimp [q]; ring
      · rw [bernoulli_weighted_sum_cons]; simp_rw [hZ]
        change (p : ℝ) * ∑ t, w t * (Z t + -q) + q * ∑ t, w t * (Z t + p) = 0
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          Finset.sum_congr rfl fun t _ ↦ show
            (p : ℝ) * (w t * (Z t + -q)) + q * (w t * (Z t + p)) =
              ((p : ℝ) + q) * (w t * Z t) from by ring,
          ← Finset.mul_sum, ih1, mul_zero]
      · rw [bernoulli_weighted_sum_cons]; simp_rw [hZ]
        change (p : ℝ) * ∑ t, w t * (Z t + -q) ^ 2 + q * ∑ t, w t * (Z t + p) ^ 2 = _
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          Finset.sum_congr rfl fun t _ ↦ show
            (p : ℝ) * (w t * (Z t + -q) ^ 2) + q * (w t * (Z t + p) ^ 2) =
              ((p : ℝ) + q) * (w t * Z t ^ 2) + ((p : ℝ) * q ^ 2 + q * (p : ℝ) ^ 2) * w t
            from by ring,
          Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ih2, ih0]
        push_cast; dsimp [q]; ring
      · rw [bernoulli_weighted_sum_cons]; simp_rw [hZ]
        change (p : ℝ) * ∑ t, w t * (Z t + -q) ^ 4 + q * ∑ t, w t * (Z t + p) ^ 4 ≤ _
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          Finset.sum_congr rfl fun t _ ↦ show
            (p : ℝ) * (w t * (Z t + -q) ^ 4) + q * (w t * (Z t + p) ^ 4) =
              ((p : ℝ) + q) * (w t * Z t ^ 4) +
                6 * ((p : ℝ) * q ^ 2 + q * (p : ℝ) ^ 2) * (w t * Z t ^ 2) +
                4 * (q * (p : ℝ) ^ 3 - (p : ℝ) * q ^ 3) * (w t * Z t) +
                ((p : ℝ) * q ^ 4 + q * (p : ℝ) ^ 4) * w t from by ring,
          Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          ih2, ih1, ih0, hpq, one_mul]
        have h4 : (p : ℝ) * q ^ 4 + q * (p : ℝ) ^ 4 ≤ 1 := by
          nlinarith [pow_le_one₀ hp0 p.property.2 (n :=
              4), pow_le_one₀ hq0 (by linarith : q ≤ 1) (n := 4)]
        have hpq1 : (p : ℝ) * q ≤ 1 :=
          (mul_le_of_le_one_right hp0 (by linarith : q ≤ 1)).trans p.property.2
        have h6 : 6 * ((p : ℝ) * q ^ 2 + q * (p : ℝ) ^ 2) * ((m : ℝ) * (p : ℝ) * q) ≤
            6 * (m : ℝ) := by
          have hpq2 : ((p : ℝ) * q) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg hp0 hq0) hpq1
          rw [show 6 * ((p : ℝ) * q ^ 2 + q * (p : ℝ) ^ 2) * ((m : ℝ) * (p : ℝ) * q) =
            6 * (m : ℝ) * ((p : ℝ) * q) ^ 2 by nlinarith]
          exact (mul_le_mul_of_nonneg_left hpq2 (by positivity)).trans_eq (mul_one _)
        push_cast; linarith

private lemma measurable_of_countable_domain {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable α] [MeasurableSingletonClass α] (f : α → β) :
    Measurable f := fun A _ ↦ by
  rw [show f ⁻¹' A = ⋃ x ∈ f ⁻¹' A, ({x} : Set α) by ext x; simp]
  exact MeasurableSet.biUnion (Set.to_countable _) fun x _ ↦ measurableSet_singleton x

private lemma injective_and_sort_eq_iff_strictMono {k : ℕ} (x : Fin k → ℝ)
    (τ : Equiv.Perm (Fin k)) :
    (Function.Injective x ∧ Tuple.sort x = τ) ↔ StrictMono (x ∘ τ) := by
  refine ⟨fun ⟨hx, h⟩ ↦ h ▸ (Tuple.monotone_sort x).strictMono_of_injective
    (hx.comp (Tuple.sort x).injective), fun hsm ↦ ?_⟩
  have hx : Function.Injective x := fun a b hab ↦ τ.symm.injective (hsm.injective (by simp [hab]))
  have hsort : StrictMono (x ∘ Tuple.sort x) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
  have hrel : StrictMono ((Tuple.sort x).symm ∘ τ) := fun a b hab ↦ by
    rw [← hsort.lt_iff_lt]; simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hsm hab
  exact ⟨hx, Equiv.ext fun i ↦ (((Tuple.sort x).apply_symm_apply (τ i)).symm.trans
    (congrArg (Tuple.sort x) (congrFun hrel.eq_id i))).symm⟩

private lemma integral_sampledPermLaw_eq_sum_permsOfSize (e : C(I, ℝ)) (S : ℕ → Bool)
    {n : ℕ} (hn : 0 < n) (g : PatternPerm → ℝ) :
    ∫ π, g π ∂((brownianSeparablePermuton e S).sampledPermLaw n hn) =
      ∑ π₀ ∈ PatternPerm.permsOfSize n,
        ((brownianSeparablePermuton e S).sampledPermLaw n hn).real {π₀} * g π₀ := by
  have hae : g =ᵐ[(brownianSeparablePermuton e S).sampledPermLaw n hn] fun π ↦
      ∑ π₀ ∈ PatternPerm.permsOfSize n, ({π₀} : Set PatternPerm).indicator (fun _ ↦ g π₀) π := by
    filter_upwards [ae_iff.mpr (Permuton.sampledPermLaw_mem_permsOfSize _ n hn)] with π hπ
    rw [Finset.sum_eq_single π (fun _ _ hne ↦ Set.indicator_of_notMem
      (Set.mem_singleton_iff.not.mpr hne.symm) _) (fun hnot ↦ absurd hπ hnot),
      Set.indicator_of_mem (Set.mem_singleton π)]
  rw [integral_congr_ae hae, integral_finsetSum _ fun π₀ _ ↦
    (integrable_const (g π₀)).indicator (measurableSet_singleton π₀)]
  exact Finset.sum_congr rfl fun π₀ _ ↦ by
    rw [integral_indicator_const (g π₀) (measurableSet_singleton π₀), smul_eq_mul]

/-- Integrability of the conditional expectation of any function `g : PatternPerm → ℝ` under
`sampledPermLaw n` across `(e, S) ~ brownianSeparableProductMeasure p`. -/
theorem integrable_integral_sampledPermLaw_brownianSeparablePermuton (p : unitInterval)
    {n : ℕ} (hn : 0 < n) (g : PatternPerm → ℝ) :
    Integrable (fun ω : C(I, ℝ) × (ℕ → Bool) ↦
      ∫ π, g π ∂((brownianSeparablePermuton ω.1 ω.2).sampledPermLaw n hn))
      (brownianSeparableProductMeasure p) := by
  simp_rw [integral_sampledPermLaw_eq_sum_permsOfSize _ _ hn g]
  refine integrable_finsetSum _ fun π₀ _ ↦ Integrable.of_bound
    ((ENNReal.measurable_toReal.comp ((Measure.measurable_coe (measurableSet_singleton π₀)).comp
      (measurable_sampledPermLaw_brownianSeparablePermuton hn))).mul
        measurable_const).aestronglyMeasurable ‖g π₀‖ (Filter.Eventually.of_forall fun ω ↦ by
      rw [norm_mul, Real.norm_of_nonneg measureReal_nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq
          (by simp [measureReal_def])))

private lemma measurable_excursionMinIdx_sorted (e : C(I, ℝ)) {m : ℕ} (j : Fin m) :
    Measurable (fun x : Fin (m + 1) → ℝ ↦ if Function.Injective x then
      excursionMinIdx e (pIcc (x (Tuple.sort x j.castSucc))) (pIcc (x (Tuple.sort x j.succ)))
      else 0) := by
  classical
  let fτ : Equiv.Perm (Fin (m + 1)) → (Fin (m + 1) → ℝ) → ℕ := fun τ x ↦
    excursionMinIdx e (pIcc (x (τ j.castSucc))) (pIcc (x (τ j.succ)))
  have hsm : ∀ τ : Equiv.Perm (Fin (m + 1)),
      MeasurableSet {x : Fin (m + 1) → ℝ | StrictMono (x ∘ τ)} := fun τ ↦ by
    rw [show {x : Fin (m + 1) → ℝ | StrictMono (x ∘ τ)} =
        ⋂ q : {q : Fin (m + 1) × Fin (m + 1) // q.1 < q.2},
          {x | x (τ q.val.1) < x (τ q.val.2)} by ext x; simp [StrictMono]]
    exact MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  rw [show (fun x : Fin (m + 1) → ℝ ↦ if Function.Injective x then
        excursionMinIdx e (pIcc (x (Tuple.sort x j.castSucc))) (pIcc (x (Tuple.sort x j.succ)))
        else 0) =
      fun x ↦ ∑ τ : Equiv.Perm (Fin (m + 1)), if StrictMono (x ∘ τ) then fτ τ x else 0 from
    funext fun x ↦ by
      by_cases hx : Function.Injective x
      · simp only [hx, ↓reduceIte]
        rw [Finset.sum_eq_single (Tuple.sort x) (fun τ _ hne ↦ ite_eq_right_iff.mpr fun hsm ↦
            absurd ((injective_and_sort_eq_iff_strictMono x τ).mpr hsm).2.symm hne)
          (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left_iff.mpr fun h ↦
          absurd ((injective_and_sort_eq_iff_strictMono x _).mp ⟨hx, rfl⟩) h]
      · simp only [hx, ↓reduceIte]
        exact (Finset.sum_eq_zero fun τ _ ↦ ite_eq_right_iff.mpr fun hsm ↦
          absurd ((injective_and_sort_eq_iff_strictMono x τ).mpr hsm).1 hx).symm]
  exact Finset.measurable_sum _ fun τ _ ↦ Measurable.ite (hsm τ)
    (measurable_excursionMinIdx.comp ((measurable_const (a := e)).prodMk
      ((continuous_pIcc.measurable.comp (measurable_pi_apply _)).prodMk
        (continuous_pIcc.measurable.comp (measurable_pi_apply _))))) measurable_const

private lemma integral_sampledPermLaw_des_fn {m : ℕ} (p : unitInterval) (h : ℕ → ℝ) :
    ∫ ω, (∫ π, h (min π.des (m + 1))
        ∂((brownianSeparablePermuton ω.1 ω.2).sampledPermLaw (m + 1) (Nat.succ_pos m)))
      ∂(brownianSeparableProductMeasure p) =
    ∫ s : Fin m → Bool, h (falseCount s)
      ∂(Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false p) := by
  classical
  let hn := Nat.succ_pos m; let μEx := (vervaatExcursionMeasure : Measure C(I, ℝ))
  let μS := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p
  let μU := Measure.pi fun _ : Fin (m + 1) ↦ unitUniformMeasure
  let μB := Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false p
  let B : ℝ := (Finset.range (m + 2)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ fun d ↦ ‖h d‖
  rw [brownianSeparableProductMeasure_def, integral_prod _ (by
    simpa only [brownianSeparableProductMeasure_def] using
      integrable_integral_sampledPermLaw_brownianSeparablePermuton p hn
        (fun π ↦ h (min π.des (m + 1))))]
  have hae_ex : ∀ᵐ e ∂μEx,
      ∫ S, (∫ π, h (min π.des (m + 1))
        ∂((brownianSeparablePermuton e S).sampledPermLaw (m + 1) hn)) ∂μS =
      ∫ s : Fin m → Bool, h (falseCount s) ∂μB := by
    filter_upwards [ae_isGoodExcursionPath_stdBrownianExcursion,
      ae_interior_min_stdBrownianExcursion,
      ae_isAEContinuumTotalOrder_brownianSeparableRel] with e he hint hR_all
    let idxInj : (Fin (m + 1) → ℝ) → Fin m → ℕ := fun x j ↦ if Function.Injective x then
      excursionMinIdx e (pIcc (x (Tuple.sort x j.castSucc))) (pIcc (x (Tuple.sort x j.succ)))
      else 0
    let H : (ℕ → Bool) × (Fin (m + 1) → ℝ) → ℝ :=
      fun q ↦ h (falseCount fun j ↦ q.1 (idxInj q.2 j))
    have hH_meas : Measurable H :=
      (measurable_of_countable_domain fun s : Fin m → Bool ↦ h (falseCount s)).comp
        (measurable_pi_iff.mpr fun j A _ ↦ by
          rw [show (fun q : (ℕ → Bool) × (Fin (m + 1) → ℝ) ↦ q.1 (idxInj q.2 j)) ⁻¹' A =
              ⋃ b ∈ A, ⋃ k : ℕ, {q | idxInj q.2 j = k} ∩ {q | q.1 k = b} by ext q; simp]
          exact MeasurableSet.biUnion A.to_countable fun b _ ↦ MeasurableSet.iUnion fun k ↦
            (measurableSet_eq_fun ((measurable_excursionMinIdx_sorted e j).comp measurable_snd)
              measurable_const).inter (measurableSet_eq_fun
                ((measurable_pi_apply k).comp measurable_fst) measurable_const))
    have hH_int : Integrable H (μS.prod μU) :=
      Integrable.of_bound hH_meas.aestronglyMeasurable B (Filter.Eventually.of_forall fun q ↦
        Finset.le_sup' (fun d ↦ ‖h d‖) (Finset.mem_range.mpr (by
          have := falseCount_le (fun j ↦ q.1 (idxInj q.2 j)); omega)))
    have hS_eq : ∀ S : ℕ → Bool,
        ∫ π, h (min π.des (m + 1)) ∂((brownianSeparablePermuton e S).sampledPermLaw (m + 1) hn) =
          ∫ x, H (S, x) ∂μU := fun S ↦ by
      have hR := hR_all S
      have htu : Measurable (fun x : Fin (m + 1) → ℝ ↦
          fun i ↦ (x i, orderLevelFun (brownianSeparableRel e S) (x i))) :=
        measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).prodMk
          ((measurable_orderLevelFun hR.measurableSet).comp (measurable_pi_apply i))
      rw [sampledPermLaw_brownianSeparablePermuton_eq_map hn hR, integral_map
        ((measurable_inducedPatternPerm hn).comp htu).aemeasurable
        (measurable_of_countable_domain _).aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [ae_slice_cartesian_brownianSeparable he hint S hR] with
        x ⟨hx_inj, _, _, hdes⟩
      have hle : (inducedPatternPerm hn (fun i ↦
          (x i, orderLevelFun (brownianSeparableRel e S) (x i)))).des ≤ m + 1 := by
        have := (inducedPatternPerm hn (fun i ↦
          (x i, orderLevelFun (brownianSeparableRel e S) (x i)))).des_le_pred
        have := size_inducedPatternPerm hn
          (fun i ↦ (x i, orderLevelFun (brownianSeparableRel e S) (x i))); omega
      dsimp only [H, Function.comp_apply]; rw [min_eq_left hle]
      change h _ = h (falseCount fun j ↦ S (idxInj x j))
      simp only [idxInj, hx_inj, ↓reduceIte, falseCount]; exact congrArg h hdes
    simp_rw [hS_eq]; rw [← integral_prod H hH_int, integral_prod_symm H hH_int]
    have hae_x : ∀ᵐ x ∂μU, ∫ S, H (S, x) ∂μS = ∫ s : Fin m → Bool, h (falseCount s) ∂μB := by
      filter_upwards [ae_slice_cartesian_brownianSeparable he hint (fun _ ↦ true)
        (hR_all (fun _ ↦ true))] with x ⟨hx_inj, hidx_inj, _, _⟩
      have hinj : Function.Injective (idxInj x) := by
        simpa only [idxInj, hx_inj, ↓reduceIte] using hidx_inj
      have hmap_S : μS.map (fun S : ℕ → Bool ↦ fun j : Fin m ↦ S (idxInj x j)) = μB := by
        dsimp [μS, μB]
        rw [Measure.map_infinitePi_infinitePi_of_inj hinj, Measure.infinitePi_eq_pi]
      rw [← hmap_S, integral_map (measurable_pi_iff.mpr fun j ↦
        measurable_pi_apply (idxInj x j)).aemeasurable
        (measurable_of_countable_domain
          fun s : Fin m → Bool ↦ h (falseCount s)).aestronglyMeasurable]
    rw [integral_congr_ae hae_x]; simp [μU]
  rw [integral_congr_ae hae_ex]; simp [μEx, μB]

private lemma ae_sampledPermLaw_des_le (ω : C(I, ℝ) × (ℕ → Bool)) (m : ℕ) :
    ∀ᵐ π ∂((brownianSeparablePermuton ω.1 ω.2).sampledPermLaw (m + 1) (Nat.succ_pos m)),
      π.des ≤ m := by
  filter_upwards [ae_iff.mpr (Permuton.sampledPermLaw_mem_permsOfSize _ (m + 1)
    (Nat.succ_pos m))] with π hπ
  have := PatternPerm.mem_permsOfSize.mp hπ; have := π.des_le_pred; omega

/-- **Exact binomial descent distribution**: for every `p : unitInterval`, `n ≥ 1`, and `k : ℕ`,
under the annealed `n`-point sample measure of `brownianSeparablePermuton` the descent statistic
`PatternPerm.des` has the `Binomial(n - 1, 1 - p)` distribution. -/
theorem measureReal_bind_sampledPermLaw_des_brownianSeparablePermuton (p : unitInterval)
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ((brownianSeparableProductMeasure p).bind fun ω ↦
      (brownianSeparablePermuton ω.1 ω.2).sampledPermLaw n hn).real {π | π.des = k} =
      if k ≤ n - 1 then
        ((n - 1).choose k : ℝ) * (1 - (p : ℝ)) ^ k * (p : ℝ) ^ (n - 1 - k)
      else 0 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; rw [Nat.add_sub_cancel m 1]
  have hmeas : MeasurableSet {π : PatternPerm | π.des = k} := (Set.to_countable _).measurableSet
  rw [Measure.bind_apply_real (measurable_sampledPermLaw_brownianSeparablePermuton hn).aemeasurable
    hmeas (Filter.Eventually.of_forall fun _ ↦ measure_ne_top _ _)]
  by_cases hkm : k ≤ m
  · have hlhs : (fun ω : C(I, ℝ) × (ℕ → Bool) ↦
        ((brownianSeparablePermuton ω.1 ω.2).sampledPermLaw (m + 1) hn).real {π | π.des = k}) =
        fun ω ↦ ∫ π, (if min π.des (m + 1) = k then (1 : ℝ) else 0)
          ∂((brownianSeparablePermuton ω.1 ω.2).sampledPermLaw (m + 1) hn) := by
      ext ω
      have hae : (fun π : PatternPerm ↦ if min π.des (m + 1) = k then (1 : ℝ) else 0) =ᵐ[
          (brownianSeparablePermuton ω.1 ω.2).sampledPermLaw (m + 1) hn]
          ({π : PatternPerm | π.des = k} : Set PatternPerm).indicator (fun _ ↦ (1 : ℝ)) :=
        (ae_sampledPermLaw_des_le ω m).mono fun π hπ ↦ by
          simp only [min_eq_left (by omega : π.des ≤ m + 1), Set.indicator_apply, Set.mem_ofPred_eq]
      symm
      rw [integral_congr_ae hae, integral_indicator_const (1 : ℝ) hmeas, smul_eq_mul, mul_one]
    have hrhs : ∫ s : Fin m → Bool, (if falseCount s = k then (1 : ℝ) else 0)
        ∂(Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false p) =
        (Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false p).real
          {s : Fin m → Bool | falseCount s = k} := by
      rw [show (fun s : Fin m → Bool ↦ if falseCount s = k then (1 : ℝ) else 0) =
          ({s : Fin m → Bool | falseCount s = k} : Set (Fin m → Bool)).indicator (fun _ ↦ (1 : ℝ))
        from funext fun _ ↦ by simp [Set.indicator_apply],
        integral_indicator_const (1 : ℝ) (Set.to_countable _).measurableSet, smul_eq_mul, mul_one]
    rw [hlhs]; exact ((integral_sampledPermLaw_des_fn (m := m) p fun d ↦
      if d = k then (1 : ℝ) else 0).trans hrhs).trans (measureReal_pi_bernoulli_falseCount m p k)
  · have hzero : ∀ ω : C(I, ℝ) × (ℕ → Bool),
        ((brownianSeparablePermuton ω.1 ω.2).sampledPermLaw (m + 1) hn).real
          {π | π.des = k} = 0 := fun ω ↦ by
      have hm0 : ((brownianSeparablePermuton ω.1 ω.2).sampledPermLaw (m + 1) hn)
          {π | π.des = k} = 0 := by
        rw [show {π : PatternPerm | π.des = k} =
          {π : PatternPerm | ¬ π.des ≠ k} by ext; simp, ← ae_iff]
        filter_upwards [ae_sampledPermLaw_des_le ω m] with π hπ hdes; omega
      simp [measureReal_def, hm0]
    simp [hzero, hkm]

/-- **Fourth centered moment bound for sampled descents**: for every `p : unitInterval` and
`1 < n`, the fourth centered moment of `PatternPerm.des` around `(n - 1) * (1 - p)` under
`brownianSeparableProductMeasure p` is at most `3 * (n - 1) ^ 2`. -/
theorem integral_sampledPermLaw_des_fourthMoment_le_brownianSeparablePermuton (p : unitInterval)
    {n : ℕ} (hn : 1 < n) :
    ∫ ω, (∫ π, ((π.des : ℝ) - (n - 1 : ℝ) * (1 - (p : ℝ))) ^ 4
        ∂((brownianSeparablePermuton ω.1 ω.2).sampledPermLaw n (by omega)))
      ∂(brownianSeparableProductMeasure p) ≤ 3 * (n - 1 : ℝ) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm_cast : ((m + 1 : ℕ) - 1 : ℝ) = (m : ℝ) := by push_cast; ring
  have hlhs : (fun ω : C(I, ℝ) × (ℕ → Bool) ↦
      ∫ π, ((π.des : ℝ) - ((m + 1 : ℕ) - 1 : ℝ) * (1 - (p : ℝ))) ^ 4
        ∂((brownianSeparablePermuton ω.1 ω.2).sampledPermLaw (m + 1) (Nat.succ_pos m))) =
      fun ω ↦ ∫ π, (((min π.des (m + 1) : ℕ) : ℝ) - (m : ℝ) * (1 - (p : ℝ))) ^ 4
        ∂((brownianSeparablePermuton ω.1 ω.2).sampledPermLaw (m + 1) (Nat.succ_pos m)) := by
    ext ω; refine integral_congr_ae ((ae_sampledPermLaw_des_le ω m).mono fun π hπ ↦ ?_)
    simp only [min_eq_left (by omega : π.des ≤ m + 1), hm_cast]
  rw [hlhs, integral_sampledPermLaw_des_fn p (fun d ↦ ((d : ℝ) - (m : ℝ) * (1 - (p : ℝ))) ^ 4),
    hm_cast, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul, measureReal_pi_bernoulli_singleton]
  exact (bernoulli_centered_moments m p).2.2.2

/-! ### 2. Corner-Corridor Intervals and Corner Positivity -/

private def uniqueMinSet : Set (C(I, ℝ) × I × I) :=
  {p | p.2.1 ≤ p.2.2 ∧ intervalArgmin p.1 p.2.1 p.2.2 ∈ Set.Ioo p.2.1 p.2.2 ∧
    ∀ t ∈ Set.Icc p.2.1 p.2.2,
      p.1 t = sInf (p.1 '' Set.Icc p.2.1 p.2.2) → t = intervalArgmin p.1 p.2.1 p.2.2}

private def corridorEvent (δ : ℝ) (b : Bool) : Set (C(I, ℝ) × (ℕ → Bool)) :=
  ⋃ (q : ℚ) (r : ℚ) (_ : 0 < (q : ℝ) ∧ (q : ℝ) < (r : ℝ) ∧ (r : ℝ) < δ),
    let u := pIcc (q : ℝ); let v := pIcc (r : ℝ); let w := pIcc (1 - δ)
    {ω | (ω.1, u, w) ∈ uniqueMinSet ∧
      intervalArgmin ω.1 u w < v ∧ ω.2 (excursionMinIdx ω.1 u w) = b}

private lemma measurableSet_corridorEvent (δ : ℝ) (b : Bool) :
    MeasurableSet (corridorEvent δ b) := by
  refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun _ ↦ ?_
  let u := pIcc (q : ℝ); let v := pIcc (r : ℝ); let w := pIcc (1 - δ)
  have hp : Measurable (fun ω : C(I, ℝ) × (ℕ → Bool) ↦ (ω.1, u, w)) :=
    measurable_fst.prodMk (measurable_const (a := (u, w)))
  have hm3 : MeasurableSet {ω : C(I, ℝ) × (ℕ → Bool) | ω.2 (excursionMinIdx ω.1 u w) = b} := by
    rw [show {ω : C(I, ℝ) × (ℕ → Bool) | ω.2 (excursionMinIdx ω.1 u w) = b} =
        ⋃ k : ℕ, {ω | excursionMinIdx ω.1 u w = k} ∩ {ω | ω.2 k = b} by ext ω; simp]
    exact MeasurableSet.iUnion fun k ↦
      ((measurableSet_singleton k).preimage (measurable_excursionMinIdx.comp hp)).inter
        ((measurableSet_singleton b).preimage ((measurable_pi_apply k).comp measurable_snd))
  exact (measurableSet_unique_interior_min.preimage hp).inter
    (((measurableSet_Iio (a := v)).preimage (measurable_intervalArgmin.comp hp)).inter hm3)

private lemma pIcc_rat_coe {q : ℚ} (h0 : 0 ≤ (q : ℝ)) (h1 : (q : ℝ) ≤ 1) :
    (pIcc (q : ℝ) : ℝ) = q := pIcc_coe_of_mem h0 h1

private lemma unitUniformMeasure_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    unitUniformMeasure (Set.Ioo a b) = ENNReal.ofReal (b - a) ∧
      unitUniformMeasure.real (Set.Ioo a b) = b - a := by
  have hv : unitUniformMeasure (Set.Ioo a b) = ENNReal.ofReal (b - a) := by
    rw [unitUniformMeasure_def, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left
        (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)), Real.volume_Ioo]
  exact ⟨hv, by rw [measureReal_def, hv, ENNReal.toReal_ofReal (sub_pos.mpr hab).le]⟩

private lemma exists_corridor_of_mem_corridorEvent {δ : ℝ} (hδ₁ : δ < 1 / 2)
    {b : Bool} {ω : C(I, ℝ) × (ℕ → Bool)} (hω : ω ∈ corridorEvent δ b) :
    ∃ t₀ m₀ : ℝ, 0 ≤ t₀ ∧ t₀ < m₀ ∧ m₀ < δ ∧
      ∀ x ∈ Set.Ioo t₀ m₀, ∀ y ∈ Set.Ioo m₀ (1 - δ),
        if b then brownianSeparableRel ω.1 ω.2 x y else brownianSeparableRel ω.1 ω.2 y x := by
  simp only [corridorEvent, Set.mem_iUnion] at hω
  obtain ⟨q, r, ⟨hq₀, _, hrδ⟩, ⟨_, hm_Ioo, huniq⟩, hmv, hsign⟩ := hω
  let u := pIcc (q : ℝ); let v := pIcc (r : ℝ); let w := pIcc (1 - δ)
  have hu_coe := pIcc_rat_coe hq₀.le (by linarith)
  have hv_coe := pIcc_rat_coe (by linarith) (by linarith)
  have hw_coe : (w : ℝ) = 1 - δ := pIcc_coe_of_mem (by linarith) (by linarith)
  let m := intervalArgmin ω.1 u w
  have hm_lt_δ : (m : ℝ) < δ := (hv_coe ▸ Subtype.coe_lt_coe.mpr hmv).trans hrδ
  have hq_lt_m : (q : ℝ) < (m : ℝ) := hu_coe ▸ Subtype.coe_lt_coe.mpr hm_Ioo.1
  refine ⟨(q : ℝ), (m : ℝ), hq₀.le, hq_lt_m, hm_lt_δ, fun x hx y hy ↦ ?_⟩
  let x' : I := ⟨x, by linarith [hx.1], by linarith [hx.2, hm_lt_δ, hδ₁]⟩
  let y' : I := ⟨y, by linarith [hy.1, hq₀.trans hq_lt_m], by linarith [hy.2]⟩
  have hux' : u ≤ x' := Subtype.coe_le_coe.mp (hu_coe.trans_le hx.1.le)
  have hy'w : y' ≤ w := Subtype.coe_le_coe.mp (hy.2.le.trans_eq hw_coe.symm)
  have hx'm : x' < m := Subtype.coe_lt_coe.mp hx.2
  have hmy' : m < y' := Subtype.coe_lt_coe.mp hy.1
  have hx'y' : x' < y' := hx'm.trans hmy'; have huw : u ≤ w := hux'.trans (hx'y'.le.trans hy'w)
  have huniq_xy : ∀ t ∈ Set.Icc x' y', ω.1 t = sInf (ω.1 '' Set.Icc x' y') → t = m :=
    fun t ht het ↦ huniq t ⟨hux'.trans ht.1, ht.2.trans hy'w⟩
      (het.trans (sInf_Icc_eq_of_subset hx'y'.le hux' hy'w hx'm.le hmy'.le
        (apply_intervalArgmin_eq_sInf ω.1 huw)))
  have harg_xy : intervalArgmin ω.1 x' y' = m :=
    huniq_xy _ (intervalArgmin_mem_Icc ω.1 hx'y'.le) (apply_intervalArgmin_eq_sInf ω.1 hx'y'.le)
  have hidx_xy : excursionMinIdx ω.1 x' y' = excursionMinIdx ω.1 u w := by
    rw [excursionMinIdx_def, excursionMinIdx_def, min_eq_left hx'y'.le, max_eq_right hx'y'.le,
      min_eq_left huw, max_eq_right huw, harg_xy]
  have hidx_yx : excursionMinIdx ω.1 y' x' = excursionMinIdx ω.1 u w := by
    rw [excursionMinIdx_def, min_comm y' x', max_comm y' x', ← excursionMinIdx_def, hidx_xy]
  cases b <;> [change brownianSeparableRel ω.1 ω.2 (y' : ℝ) (x' : ℝ);
      change brownianSeparableRel ω.1 ω.2 (x' : ℝ) (y' : ℝ)] <;> rw [brownianSeparableRel_coe_iff]
  · refine ⟨hx'y'.ne', ?_, ?_, Or.inr ⟨hx'y', (congrArg ω.2 hidx_yx).trans hsign⟩⟩
    · simpa [min_eq_right hx'y'.le, max_eq_left hx'y'.le, harg_xy] using ⟨hx'm, hmy'⟩
    · simpa [min_eq_right hx'y'.le, max_eq_left hx'y'.le, harg_xy] using huniq_xy
  · refine ⟨hx'y'.ne, ?_, ?_, Or.inl ⟨hx'y', (congrArg ω.2 hidx_xy).trans hsign⟩⟩
    · simpa [min_eq_left hx'y'.le, max_eq_right hx'y'.le, harg_xy] using ⟨hx'm, hmy'⟩
    · simpa [min_eq_left hx'y'.le, max_eq_right hx'y'.le, harg_xy] using huniq_xy

private lemma exists_pIcc_lt_of_lt {e : C(I, ℝ)} (t b : ℝ) (ht : e (pIcc t) < b) :
    ∃ η > 0, ∀ s, |s - t| < η → e (pIcc s) < b := by
  obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.mp
    (e.continuous.comp continuous_pIcc).continuousAt (b - e (pIcc t)) (sub_pos.mpr ht)
  exact ⟨η, hη, fun s hs ↦ by
    have hd := h (by simpa [Real.dist_eq] using hs)
    rw [Function.comp_apply, Function.comp_apply, Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]⟩

private lemma exists_initial_corridor_bound {e : C(I, ℝ)} (he : IsGoodExcursionPath e)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) :
    let w := pIcc (1 - δ)
    ∃ x₀ : I, 0 < x₀ ∧ (x₀ : ℝ) ≤ δ ∧ ∀ z ∈ Set.Icc x₀ w, e x₀ ≤ e z := by
  intro w; obtain ⟨he0, _, he_pos, _, _⟩ := (isGoodExcursionPath_iff e).mp he
  let δI : I := ⟨δ, hδ₀.le, by linarith⟩
  have hw_coe : (w : ℝ) = 1 - δ := pIcc_coe_of_mem (by linarith) (by linarith)
  have hδw : δI ≤ w := Subtype.coe_le_coe.mp (by rw [hw_coe]; dsimp [δI]; linarith)
  let m_mid := intervalArgmin e δI w; let B := e m_mid
  have hm_mid := intervalArgmin_mem_Icc e hδw
  have hB_pos : 0 < B := he_pos m_mid ⟨lt_of_lt_of_le (Subtype.coe_lt_coe.mp hδ₀) hm_mid.1,
    lt_of_le_of_lt hm_mid.2 (Subtype.coe_lt_coe.mp (by change (w : ℝ) < 1; rw [hw_coe]; linarith))⟩
  let K : Set ℝ := Set.Icc 0 δ ∩ (fun t ↦ e (pIcc t)) ⁻¹' Set.Iic B
  have hK_closed : IsClosed K :=
    isClosed_Icc.inter (isClosed_Iic.preimage (e.continuous.comp continuous_pIcc))
  have hK_ne : K.Nonempty := ⟨0, ⟨le_rfl, hδ₀.le⟩, by simpa [pIcc_zero, he0] using hB_pos.le⟩
  have hK_bdd : BddAbove K := ⟨δ, fun _ ht ↦ ht.1.2⟩
  let t₀ := sSup K; let x₀ := pIcc t₀
  have ht₀_mem : t₀ ∈ K := hK_closed.csSup_mem hK_ne hK_bdd
  have hx₀_coe : (x₀ : ℝ) = t₀ := pIcc_coe_of_mem ht₀_mem.1.1 (by linarith [ht₀_mem.1.2])
  have hx₀_pos : 0 < x₀ := by
    obtain ⟨η, hη, hη_lt⟩ :=
      exists_pIcc_lt_of_lt 0 B (show e (pIcc 0) < B by rw [pIcc_zero, he0]; exact hB_pos)
    have ht₁ : 0 < min (η / 2) δ := lt_min (half_pos hη) hδ₀
    exact Subtype.coe_lt_coe.mp (hx₀_coe ▸ ht₁.trans_le (le_csSup hK_bdd ⟨⟨ht₁.le,
      min_le_right _ _⟩, (hη_lt _ (by rw [sub_zero, abs_of_pos ht₁]
                                      linarith [min_le_left (η / 2) δ])).le⟩))
  have hex₀_eq : e x₀ = B := by
    refine le_antisymm ht₀_mem.2 ?_; by_contra hlt; push Not at hlt
    have ht₀_lt_δ : t₀ < δ := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by
      linarith [apply_intervalArgmin_le e hδw ⟨le_rfl, hδw⟩,
        (Subtype.ext (hx₀_coe.trans heq) : x₀ = δI) ▸ hlt]
    obtain ⟨η, hη, hη_lt⟩ := exists_pIcc_lt_of_lt t₀ B (by simpa [x₀] using hlt)
    have ht₂ : t₀ < min (t₀ + η / 2) δ := lt_min (by linarith) ht₀_lt_δ
    exact (le_csSup hK_bdd ⟨⟨by linarith [ht₀_mem.1.1], min_le_right _ _⟩, (hη_lt _ (by
      rw [abs_of_pos (sub_pos.mpr ht₂)]; linarith [min_le_left (t₀ + η / 2) δ])).le⟩).not_gt ht₂
  refine ⟨x₀, hx₀_pos, hx₀_coe.trans_le ht₀_mem.1.2, fun z hz ↦ ?_⟩; rw [hex₀_eq]
  by_cases hzδ : (z : ℝ) ≤ δ
  · by_contra hlt; push Not at hlt
    have hzx₀ : z = x₀ := le_antisymm (Subtype.coe_le_coe.mp (hx₀_coe ▸
      le_csSup hK_bdd ⟨⟨z.property.1, hzδ⟩, by simpa [pIcc_coe_val] using hlt.le⟩)) hz.1
    linarith [hzx₀ ▸ hex₀_eq]
  · push Not at hzδ; exact apply_intervalArgmin_le e hδw ⟨Subtype.coe_le_coe.mp hzδ.le, hz.2⟩

private lemma exists_next_corridor_step {e : C(I, ℝ)} (he : IsGoodExcursionPath e)
    {δ : ℝ} (hδ₁ : δ < 1 / 2) {x : I} (hx₀ : 0 < x) (hxδ : (x : ℝ) ≤ δ)
    (hx_min : ∀ z ∈ Set.Icc x (pIcc (1 - δ)), e x ≤ e z) :
    let w := pIcc (1 - δ)
    ∃ q r : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < (r : ℝ) ∧ (r : ℝ) < (x : ℝ) ∧
      let u := pIcc (q : ℝ); let v := pIcc (r : ℝ); let m := intervalArgmin e u w
      (u ≤ w ∧ m ∈ Set.Ioo u w ∧ ∀ t ∈ Set.Icc u w, e t = sInf (e '' Set.Icc u w) → t = m) ∧
      m < v ∧ m < x ∧ 0 < m ∧ ∀ z ∈ Set.Icc m w, e m ≤ e z := by
  intro w; obtain ⟨he0, _, he_pos, he_nmono, _⟩ := (isGoodExcursionPath_iff e).mp he
  have hδ₀ : 0 ≤ δ := le_trans x.property.1 hxδ
  have hw_coe : (w : ℝ) = 1 - δ := pIcc_coe_of_mem (by linarith) (by linarith)
  have hxw : x < w := Subtype.coe_lt_coe.mp (by rw [hw_coe]; linarith)
  have hex_pos : 0 < e x :=
    he_pos x ⟨hx₀, Subtype.coe_lt_coe.mp (by change (x : ℝ) < 1; linarith)⟩
  obtain ⟨η, hη_pos, hη⟩ :=
    exists_pIcc_lt_of_lt 0 (e x) (show e (pIcc 0) < e x by rw [pIcc_zero, he0]; exact hex_pos)
  obtain ⟨q₁, hq₁_pos, hq₁_lt⟩ := exists_rat_btwn (lt_min hη_pos (Subtype.coe_lt_coe.mpr hx₀))
  obtain ⟨q₀, hq₀_pos, hq₀_lt⟩ := exists_rat_btwn hq₁_pos
  have hq₁_x : (q₁ : ℝ) < (x : ℝ) := (lt_min_iff.mp hq₁_lt).2
  have hu₀_coe := pIcc_rat_coe hq₀_pos.le (by linarith [x.property.2])
  have hu₁_coe := pIcc_rat_coe hq₁_pos.le (by linarith [x.property.2])
  have hnmono := (he_nmono q₀ q₁ (by exact_mod_cast hq₀_pos.le) (by exact_mod_cast hq₀_lt)
    (by exact_mod_cast hq₁_x.le.trans x.property.2)).1
  rw [MonotoneOn] at hnmono; push Not at hnmono
  obtain ⟨a, ha_mem, s, hs_mem, has_le, hes_lt_a⟩ := hnmono
  have has_lt : a < s := lt_of_le_of_ne has_le fun h ↦ hes_lt_a.ne (congrArg e h.symm)
  have ha_pos : 0 < (a : ℝ) := hq₀_pos.trans_le (hu₀_coe ▸ Subtype.coe_le_coe.mpr ha_mem.1)
  have hs_lt_x : s < x := Subtype.coe_lt_coe.mp
    ((Subtype.coe_le_coe.mpr hs_mem.2).trans_lt (hu₁_coe.trans_lt hq₁_x))
  have hes_lt_x : e s < e x := by
    simpa [pIcc_coe_val] using hη (s : ℝ) (by
      rw [sub_zero, abs_of_nonneg s.property.1]
      exact (Subtype.coe_le_coe.mpr hs_mem.2).trans_lt (hu₁_coe.trans_lt (lt_min_iff.mp hq₁_lt).1))
  obtain ⟨ηa, hηa_pos, hηa⟩ : ∃ ηa > 0, ∀ t, |t - (a : ℝ)| < ηa → e s < e (pIcc t) := by
    obtain ⟨ηa, hηa, h⟩ := Metric.continuousAt_iff.mp
      (e.continuous.comp continuous_pIcc).continuousAt (e a - e s) (sub_pos.mpr hes_lt_a)
    exact ⟨ηa, hηa, fun t ht ↦ by
      have hd := h (by simpa [Real.dist_eq] using ht)
      rw [Function.comp_apply, Function.comp_apply, pIcc_coe_val, Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]⟩
  have has_coe : (a : ℝ) < (s : ℝ) := Subtype.coe_lt_coe.mpr has_lt
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn
    (show max 0 ((a : ℝ) - ηa / 2) < min (s : ℝ) ((a : ℝ) + ηa / 2) by
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨ha_pos.trans has_coe, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
  have hq_pos : 0 < (q : ℝ) := (le_max_left _ _).trans_lt hq_lo
  have hq_lt_s : (q : ℝ) < (s : ℝ) := hq_hi.trans_le (min_le_left _ _)
  let u := pIcc (q : ℝ)
  have hu_coe := pIcc_rat_coe hq_pos.le (hq_lt_s.le.trans s.property.2)
  have hus : u < s := Subtype.coe_lt_coe.mp (hu_coe.trans_lt hq_lt_s)
  have hes_lt_u : e s < e u := hηa (q : ℝ) (abs_lt.mpr
    ⟨by linarith [le_max_right (0 : ℝ) ((a : ℝ) - ηa / 2)],
     by linarith [min_le_right (s : ℝ) ((a : ℝ) + ηa / 2)]⟩)
  have hux : u < x := hus.trans hs_lt_x; have huw : u ≤ w := (hux.trans hxw).le
  let mx := intervalArgmin e u x; have hmx_Icc := intervalArgmin_mem_Icc e hux.le
  have hemx_le_s : e mx ≤ e s := apply_intervalArgmin_le e hux.le ⟨hus.le, hs_lt_x.le⟩
  have hmx_Ioo : mx ∈ Set.Ioo u x :=
    ⟨lt_of_le_of_ne hmx_Icc.1 fun h ↦ (hemx_le_s.trans_lt hes_lt_u).ne (congrArg e h.symm),
      lt_of_le_of_ne hmx_Icc.2 fun h ↦ (hemx_le_s.trans_lt hes_lt_x).ne (congrArg e h)⟩
  have hmx_le_uw : ∀ z ∈ Set.Icc u w, e mx ≤ e z := fun z hz ↦ by
    by_cases hzx : z ≤ x
    · exact apply_intervalArgmin_le e hux.le ⟨hz.1, hzx⟩
    · exact (hemx_le_s.trans_lt hes_lt_x).le.trans (hx_min z ⟨(not_le.mp hzx).le, hz.2⟩)
  have hsInf_uw : sInf (e '' Set.Icc u w) = e mx := le_antisymm
    (csInf_le (isCompact_Icc.image e.continuous).bddBelow
      ⟨mx, ⟨hmx_Ioo.1.le, (hmx_Ioo.2.trans hxw).le⟩, rfl⟩)
    (le_csInf ((nonempty_Icc.mpr huw).image e) fun _ ⟨z, hz, hze⟩ ↦ hze ▸ hmx_le_uw z hz)
  have huniq_uw : ∀ t ∈ Set.Icc u w, e t = sInf (e '' Set.Icc u w) → t = mx := fun t ht het ↦ by
    have htu : u < t := lt_of_le_of_ne ht.1 fun h ↦
      (hemx_le_s.trans_lt hes_lt_u).ne ((het.trans hsInf_uw).symm.trans (congrArg e h.symm))
    have htx : t < x := by
      by_contra hge; push Not at hge
      exact (hemx_le_s.trans_lt hes_lt_x).not_ge
        ((hx_min t ⟨hge, ht.2⟩).trans_eq (het.trans hsInf_uw))
    have hsplit : ∀ {y₁ y₂ : I}, u < y₁ → y₁ < y₂ → y₂ < x →
        e y₁ = sInf (e '' Set.Icc u w) → e y₂ = sInf (e '' Set.Icc u w) → False :=
      fun {y₁ y₂} hu1 h12 h2x h1 h2 ↦ by
        let c : I := ⟨((y₁ : ℝ) + (y₂ : ℝ)) / 2, by linarith [y₁.property.1, y₂.property.1],
          by linarith [y₁.property.2, y₂.property.2]⟩
        have hy12 : (y₁ : ℝ) < (y₂ : ℝ) := Subtype.coe_lt_coe.mpr h12
        have h1c : y₁ < c := Subtype.coe_lt_coe.mp (by dsimp [c]; linarith)
        have hc2 : c < y₂ := Subtype.coe_lt_coe.mp (by dsimp [c]; linarith)
        exact apply_ne_of_disjoint_Ioo he le_rfl ⟨hu1, h1c⟩
          (h1.trans (sInf_Icc_eq_of_subset (hu1.trans h1c).le le_rfl
            (hc2.trans (h2x.trans hxw)).le hu1.le h1c.le h1).symm)
          ⟨hc2, h2x⟩ (h2.trans (sInf_Icc_eq_of_subset (hc2.trans h2x).le (hu1.trans h1c).le hxw.le
            hc2.le h2x.le h2).symm) (h1.trans h2.symm)
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    exacts [hsplit htu hlt hmx_Ioo.2 het hsInf_uw.symm,
      hsplit hmx_Ioo.1 hgt htx hsInf_uw.symm het]
  have harg_uw : intervalArgmin e u w = mx :=
    huniq_uw _ (intervalArgmin_mem_Icc e huw) (apply_intervalArgmin_eq_sInf e huw)
  obtain ⟨r, hmr, hrx⟩ := exists_rat_btwn (Subtype.coe_lt_coe.mpr hmx_Ioo.2)
  have hv_coe := pIcc_rat_coe (by linarith [mx.property.1]) (hrx.le.trans x.property.2)
  refine ⟨q, r, hq_pos, (hu_coe ▸ Subtype.coe_lt_coe.mpr hmx_Ioo.1).trans hmr, hrx, ?_⟩
  dsimp only; rw [harg_uw]
  exact ⟨⟨huw, ⟨hmx_Ioo.1, hmx_Ioo.2.trans hxw⟩, huniq_uw⟩,
    Subtype.coe_lt_coe.mp (hmr.trans_eq hv_coe.symm), hmx_Ioo.2,
    (Subtype.coe_lt_coe.mp (hq_pos.trans_eq hu_coe.symm)).trans hmx_Ioo.1,
    fun z hz ↦ hmx_le_uw z ⟨hmx_Ioo.1.le.trans hz.1, hz.2⟩⟩

/-- **Almost-sure corner-corridor intervals**: for `0 < p < 1`, `0 < δ < 1 / 2`, and `b : Bool`,
`brownianSeparableProductMeasure p`-almost every `(e, S)` admits `0 ≤ t₀ < m₀ < δ` such that
`(t₀, m₀)` compares uniformly with `(m₀, 1 - δ)` in direction `b` under
`brownianSeparableRel e S`. -/
theorem ae_exists_corner_corridor_brownianSeparable {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    (b : Bool) :
    ∀ᵐ ω ∂(brownianSeparableProductMeasure p),
      ∃ t₀ m₀ : ℝ, 0 ≤ t₀ ∧ t₀ < m₀ ∧ m₀ < δ ∧
        ∀ x ∈ Set.Ioo t₀ m₀, ∀ y ∈ Set.Ioo m₀ (1 - δ),
          if b then brownianSeparableRel ω.1 ω.2 x y else brownianSeparableRel ω.1 ω.2 y x := by
  let μS := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p
  have hnull : (brownianSeparableProductMeasure p) (corridorEvent δ b)ᶜ = 0 := by
    rw [brownianSeparableProductMeasure_def,
      Measure.prod_apply (measurableSet_corridorEvent δ b).compl]
    refine (lintegral_eq_zero_iff
      (measurable_measure_prodMk_left (measurableSet_corridorEvent δ b).compl)).mpr ?_
    filter_upwards [ae_isGoodExcursionPath_stdBrownianExcursion] with e he
    let w := pIcc (1 - δ)
    let State := {x : I // 0 < x ∧ (x : ℝ) ≤ δ ∧ ∀ z ∈ Set.Icc x w, e x ≤ e z}
    obtain ⟨x₀, hx₀_pos, hx₀_δ, hx₀_min⟩ := exists_initial_corridor_bound he hδ₀ hδ₁
    let nextQR : State → ℚ × ℚ := fun s ↦
      let h := exists_next_corridor_step he hδ₁ s.property.1 s.property.2.1 s.property.2.2
      (h.choose, h.choose_spec.choose)
    have hQR_spec := fun s : State ↦
      (exists_next_corridor_step he hδ₁ s.property.1 s.property.2.1
          s.property.2.2).choose_spec.choose_spec
    let seq : ℕ → State := Nat.rec ⟨x₀, hx₀_pos, hx₀_δ, hx₀_min⟩ fun _ s ↦
      let h := hQR_spec s
      ⟨intervalArgmin e (pIcc ((nextQR s).1 : ℝ)) w, h.2.2.2.2.2.2.1,
        (Subtype.coe_lt_coe.mpr h.2.2.2.2.2.1).le.trans s.property.2.1, h.2.2.2.2.2.2.2⟩
    have hanti : StrictAnti (fun k : ℕ ↦ (seq (k + 1)).val) :=
      strictAnti_nat_of_succ_lt fun k ↦ (hQR_spec (seq (k + 1))).2.2.2.2.2.1
    let idx : ℕ → ℕ := fun k ↦ excursionMinIdx e (pIcc ((nextQR (seq k)).1 : ℝ)) w
    have hidx_inj : Function.Injective idx := fun i j hij ↦ by
      by_contra hne
      have hi := (hQR_spec (seq i)).2.2.2.1; have hj := (hQR_spec (seq j)).2.2.2.1
      have hne_m : intervalArgmin e (min (pIcc ((nextQR (seq i)).1 : ℝ)) w)
            (max (pIcc ((nextQR (seq i)).1 : ℝ)) w) ≠
          intervalArgmin e (min (pIcc ((nextQR (seq j)).1 : ℝ)) w)
            (max (pIcc ((nextQR (seq j)).1 : ℝ)) w) := by
        rw [min_eq_left hi.1, max_eq_right hi.1, min_eq_left hj.1, max_eq_right hj.1]
        exact hanti.injective.ne hne
      exact excursionMinIdx_ne_of_ne he
        (by rw [min_eq_left hi.1, max_eq_right hi.1]; exact hi.2.1)
        (by rw [min_eq_left hj.1, max_eq_right hj.1]; exact hj.2.1) hne_m hij
    have hsub : ∀ N : ℕ, Prod.mk e ⁻¹' (corridorEvent δ b)ᶜ ⊆
        (fun S : ℕ → Bool ↦ fun j : Fin N ↦ S (idx j.val)) ⁻¹' {fun _ : Fin N ↦ !b} := by
      intro N S hS; ext j; dsimp only [Set.mem_preimage, Set.mem_singleton_iff]
      by_contra hne
      have hSj : S (idx j.val) = b := by
        cases h1 : S (idx j.val) <;> cases hb : b <;>
          simp only [h1, hb, Bool.not_false, Bool.not_true, not_true_eq_false,
            Bool.false_eq_true] at hne ⊢
      have hspec := hQR_spec (seq j.val)
      exact hS (Set.mem_iUnion.mpr ⟨(nextQR (seq j.val)).1, Set.mem_iUnion.mpr
        ⟨(nextQR (seq j.val)).2, Set.mem_iUnion.mpr
          ⟨⟨hspec.1, hspec.2.1, hspec.2.2.1.trans_le (seq j.val).property.2.1⟩,
            hspec.2.2.2.1, hspec.2.2.2.2.1, hSj⟩⟩⟩)
    let c : ℝ := if !b then (p : ℝ) else 1 - (p : ℝ)
    have hle_pow : ∀ N : ℕ, μS.real (Prod.mk e ⁻¹' (corridorEvent δ b)ᶜ) ≤ c ^ N := fun N ↦ by
      have hproj : Measurable (fun S : ℕ → Bool ↦ fun j : Fin N ↦ S (idx j.val)) :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (idx j.val)
      have hmap : μS.map (fun S : ℕ → Bool ↦ fun j : Fin N ↦ S (idx j.val)) =
          Measure.pi fun _ : Fin N ↦ bernoulliMeasure true false p :=
        (Measure.map_infinitePi_infinitePi_of_inj
          (P := fun _ : ℕ ↦ bernoulliMeasure true false p) (α := Fin N)
          (f := fun j : Fin N ↦ idx j.val) (hidx_inj.comp Fin.val_injective)).trans
          (Measure.infinitePi_eq_pi _)
      calc μS.real (Prod.mk e ⁻¹' (corridorEvent δ b)ᶜ)
          ≤ μS.real ((fun S : ℕ → Bool ↦ fun j : Fin N ↦ S (idx j.val)) ⁻¹'
              {fun _ : Fin N ↦ !b}) := measureReal_mono (hsub N) (measure_ne_top _ _)
        _ = (Measure.pi fun _ : Fin N ↦ bernoulliMeasure true false p).real
              {fun _ : Fin N ↦ !b} := by
            rw [← hmap, map_measureReal_apply hproj (measurableSet_singleton _)]
        _ = c ^ N := by rw [measureReal_pi_bernoulli_singleton]; simp [c]
    exact (measureReal_eq_zero_iff (h := measure_ne_top _ _)).mp (le_antisymm
      (ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (by dsimp [c]; split_ifs <;> linarith)
        (by dsimp [c]; split_ifs <;> linarith)) (Filter.Eventually.of_forall hle_pow))
      measureReal_nonneg)
  filter_upwards [ae_iff.mpr hnull] with ω hω using exists_corridor_of_mem_corridorEvent hδ₁ hω

/-- **Almost-sure positive mass in bottom-left and top-left corners**: for `0 < p < 1` and
`ε > 0`, `brownianSeparablePermuton` almost surely assigns strictly positive mass to both
`[0, ε] × [0, ε]` and `[0, ε] × [1 - ε, 1]`. -/
theorem ae_pos_BL_and_TL_brownianSeparablePermuton {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂(brownianSeparableProductMeasure p),
      0 < (brownianSeparablePermuton ω.1 ω.2).toMeasure (Set.Icc 0 ε ×ˢ Set.Icc 0 ε) ∧
        0 < (brownianSeparablePermuton ω.1 ω.2).toMeasure
          (Set.Icc 0 ε ×ˢ Set.Icc (1 - ε) 1) := by
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδ₀ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ₁ : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have h2δ_ε : 2 * δ ≤ ε := by linarith [min_le_left (ε / 2) (1 / 4)]
  have hfst : MeasureTheory.QuasiMeasurePreserving Prod.fst (brownianSeparableProductMeasure p)
      (vervaatExcursionMeasure : Measure C(I, ℝ)) := by
    rw [brownianSeparableProductMeasure_def]; exact Measure.quasiMeasurePreserving_fst
  filter_upwards [hfst.ae ae_isAEContinuumTotalOrder_brownianSeparableRel,
    ae_exists_corner_corridor_brownianSeparable hp₀ hp₁ hδ₀ hδ₁ true,
    ae_exists_corner_corridor_brownianSeparable hp₀ hp₁ hδ₀ hδ₁ false] with
    ω hR_all ⟨t₁, m₁, ht₁0, ht₁m₁, hm₁δ, hcorr₁⟩ ⟨t₂, m₂, ht₂0, ht₂m₂, hm₂δ, hcorr₂⟩
  have hR := hR_all ω.2; let φ := orderLevelFun (brownianSeparableRel ω.1 ω.2)
  have hφ_meas : Measurable φ := measurable_orderLevelFun hR.measurableSet
  rw [toMeasure_brownianSeparablePermuton_of_isAEContinuumTotalOrder hR, graphMeasure_def]
  constructor <;> rw [Measure.map_apply (f := fun x : ℝ ↦ (x, φ x)) (measurable_id.prodMk hφ_meas)
    (measurableSet_Icc.prod measurableSet_Icc)]
  · refine lt_of_lt_of_le
      ((unitUniformMeasure_Ioo ht₁0 ht₁m₁ (by linarith)).1 ▸ ENNReal.ofReal_pos.mpr
        (sub_pos.mpr ht₁m₁))
      (measure_mono fun x hx ↦ ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
        orderLevelFun_nonneg _ _, ?_⟩)
    have hdisj : Disjoint {y : ℝ | brownianSeparableRel ω.1 ω.2 y x} (Set.Ioo m₁ (1 - δ)) :=
      Set.disjoint_left.mpr fun y hyx hy_mem ↦
        asymm_brownianSeparableRel (by simpa using hcorr₁ x hx y hy_mem) hyx
    have hunion : unitUniformMeasure.real {y : ℝ | brownianSeparableRel ω.1 ω.2 y x} +
        unitUniformMeasure.real (Set.Ioo m₁ (1 - δ)) ≤ 1 := by
      rw [← measureReal_union hdisj measurableSet_Ioo]
      exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq
        (by simp [measureReal_def])
    have := (unitUniformMeasure_Ioo (a := m₁) (b := 1 - δ) (by linarith) (by linarith)
      (by linarith)).2
    dsimp only [φ]; rw [orderLevelFun_def]; linarith
  · refine lt_of_lt_of_le
      ((unitUniformMeasure_Ioo ht₂0 ht₂m₂ (by linarith)).1 ▸ ENNReal.ofReal_pos.mpr
        (sub_pos.mpr ht₂m₂))
      (measure_mono fun x hx ↦ ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_,
        orderLevelFun_le_one _ _⟩)
    have hle := measureReal_mono (μ := unitUniformMeasure)
      (show Set.Ioo m₂ (1 - δ) ⊆ {y : ℝ | brownianSeparableRel ω.1 ω.2 y x} from
        fun y hy ↦ by simpa using hcorr₂ x hx y hy) (measure_ne_top _ _)
    have := (unitUniformMeasure_Ioo (a := m₂) (b := 1 - δ) (by linarith) (by linarith)
      (by linarith)).2
    dsimp only [φ]; rw [orderLevelFun_def]; change 1 - ε ≤ _; linarith

end ProbabilityTheory
