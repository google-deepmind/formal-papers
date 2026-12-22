module

public import PaperLib.Dynamics.Topological.Recurrence
public import Mathlib.Dynamics.TopologicalEntropy.NetEntropy

import PaperLib.Dynamics.ThermodynamicFormalism.Pressure
import Mathlib.Dynamics.TopologicalEntropy.Semiconj
import Mathlib.Dynamics.TopologicalEntropy.Subset

/-!
# Iterate Power Law, Inversion Symmetry, Products, and Nonwandering Concentration

Algebraic functoriality and concentration theory of Bowen--Dinaburg topological entropy
(`Dynamics.coverEntropy` and `Dynamics.coverEntropyInf`) on uniform spaces: zero-iterate and
finite-set vanishing, iterate power formulas and inversion symmetry for uniform equivalences,
product entropy bounds and exact additivity, and Bowen's nonwandering concentration theorem
$h_{\mathrm{top}}(T, X) = h_{\mathrm{top}}(T, \Omega(T))$ on compact uniform spaces.

## Main declarations

- `ExpGrowth.Monotone.expGrowthSup_add_const`, `ExpGrowth.Monotone.expGrowthInf_add_const`,
  `Dynamics.coverEntropy_iterate_zero_of_totallyBounded`, `Dynamics.coverEntropy_of_finite`,
  `Dynamics.coverEntropy_iterate`, `Dynamics.coverEntropyInf_iterate`,
  `Dynamics.coverEntropy_iterate_of_uniformContinuousOn`, `Dynamics.coverEntropy_uniformEquiv_symm`,
  `Dynamics.coverEntropy_zpow_ne_zero`, `Dynamics.coverEntropy_zpow_of_totallyBounded`.
- `Dynamics.dynEntourage_prodMap_entourageProd`, `Dynamics.netMaxcard_mul_le_prod`,
  `Dynamics.coverMincard_prod_le_mul`, `Dynamics.le_coverEntropyInf_prod`,
  `Dynamics.le_coverEntropy_prod_left`, `Dynamics.le_coverEntropy_prod_right`,
  `Dynamics.coverEntropy_prod_le`, `Dynamics.coverEntropy_prod_eq`,
  `Dynamics.coverEntropyInf_prod_eq`, `Dynamics.coverEntropy_prod_univ`.
- `Dynamics.coverEntropy_univ_eq_nonwanderingSet`,
  `Dynamics.coverEntropy_univ_le_zero_of_finite_nonwanderingSet`,
  `Dynamics.coverEntropy_univ_eq_zero_of_finite_nonwanderingSet`.
-/

@[expose] public section

open ENNReal EReal ExpGrowth Filter Function Set Subtype UniformSpace
open scoped SetRel Topology Uniformity

namespace ExpGrowth

private lemma tendsto_nat_add_div_ereal (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n + k : ℕ) : EReal) / (n : EReal)) atTop (𝓝 (1 : EReal)) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 + (k : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at h1
  have hreal : Tendsto (fun n : ℕ ↦ ((n : ℝ) + (k : ℝ)) / (n : ℝ)) atTop (𝓝 (1 : ℝ)) :=
    h1.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ by
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn; field_simp [hn'])
  exact (EReal.tendsto_coe.mpr hreal).congr' (Eventually.of_forall fun n ↦ by
    rw [EReal.coe_div]; norm_cast)

/-- Additive index-shift invariance of `expGrowthSup` for a monotone sequence `u : ℕ → ℝ≥0∞`. -/
theorem Monotone.expGrowthSup_add_const {u : ℕ → ℝ≥0∞} (hu : Monotone u) (k : ℕ) :
    expGrowthSup (fun n ↦ u (n + k)) = expGrowthSup u := by
  change expGrowthSup (u ∘ fun n ↦ n + k) = expGrowthSup u
  simpa only [one_mul] using
    hu.expGrowthSup_comp (tendsto_nat_add_div_ereal k) one_ne_zero (EReal.coe_ne_top 1)

/-- Additive index-shift invariance of `expGrowthInf` for a monotone sequence `u : ℕ → ℝ≥0∞`. -/
theorem Monotone.expGrowthInf_add_const {u : ℕ → ℝ≥0∞} (hu : Monotone u) (k : ℕ) :
    expGrowthInf (fun n ↦ u (n + k)) = expGrowthInf u := by
  change expGrowthInf (u ∘ fun n ↦ n + k) = expGrowthInf u
  simpa only [one_mul] using
    hu.expGrowthInf_comp (tendsto_nat_add_div_ereal k) one_ne_zero (EReal.coe_ne_top 1)

end ExpGrowth

namespace Dynamics

private lemma ereal_mul_biSup_le {α : Type*} {p : α → Prop} {k : ℕ} (hk : 1 ≤ k)
    {f : α → EReal} {y : EReal} (h : ∀ a, p a → (k : EReal) * f a ≤ y) :
    (k : EReal) * (⨆ a, ⨆ (_ : p a), f a) ≤ y := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hcancel (c : ℝ) (hc : 0 < c) (x : EReal) : ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * x) = x := by
    have hci : 0 < c⁻¹ := inv_pos.mpr hc; induction x with
    | bot => rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc),
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr hci)]
    | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc),
        EReal.mul_top_of_pos (EReal.coe_pos.mpr hci)]
    | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hc.ne']
  suffices h1 : (⨆ a, ⨆ (_ : p a), f a) ≤ (((k : ℝ)⁻¹ : ℝ) : EReal) * y by
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg' k); rw [← EReal.coe_natCast] at h2 ⊢
    exact h2.trans_eq (by simpa using hcancel (k : ℝ)⁻¹ (inv_pos.mpr hk_pos) y)
  refine iSup₂_le fun a ha ↦ ?_
  have h2 := mul_le_mul_of_nonneg_left (h a ha) (EReal.coe_nonneg.mpr (inv_pos.mpr hk_pos).le)
  rw [← EReal.coe_natCast, hcancel k hk_pos (f a)] at h2; exact h2

private lemma ereal_iSup_add_le {ι : Type*} [Nonempty ι] {f : ι → EReal} (hf : ∀ i, 0 ≤ f i)
    {b : EReal} (hb : 0 ≤ b) : (⨆ i, f i) + b ≤ ⨆ i, (f i + b) := by
  have hcancel (x : EReal) (c : ℝ) : (x + (c : EReal)) + ((-c : ℝ) : EReal) = x := by
    induction x <;> [simp; (norm_cast; ring); simp]
  induction b with
  | bot => exact absurd hb (not_le_of_gt EReal.bot_lt_zero)
  | top => obtain ⟨i₀⟩ := ‹Nonempty ι›; exact le_top.trans ((EReal.add_top_of_ne_bot
      (lt_of_lt_of_le EReal.bot_lt_zero (hf i₀)).ne').symm.trans_le (le_iSup (fun i ↦ f i + ⊤) i₀))
  | coe c =>
    suffices h1 : (⨆ i, f i) ≤ (⨆ i, (f i + (c : EReal))) + ((-c : ℝ) : EReal) from
      (add_le_add_left h1 (c : EReal)).trans_eq (by simpa using hcancel _ (-c))
    exact iSup_le fun i ↦ (hcancel (f i) c).symm.trans_le
      (add_le_add_left (le_iSup (fun j ↦ f j + (c : EReal)) i) _)

private lemma ereal_biSup_add_biSup_le {α β : Type*} {p : α → Prop} {q : β → Prop}
    (hp : ∃ a, p a) (hq : ∃ b, q b) {f : α → EReal} {g : β → EReal}
    (hf : ∀ a, p a → 0 ≤ f a) (hg : ∀ b, q b → 0 ≤ g b) :
    (⨆ a, ⨆ (_ : p a), f a) + (⨆ b, ⨆ (_ : q b), g b) ≤
      ⨆ a, ⨆ (_ : p a), ⨆ b, ⨆ (_ : q b), (f a + g b) := by
  have : Nonempty {a // p a} := ⟨⟨hp.choose, hp.choose_spec⟩⟩
  have hB_ne : Nonempty {b // q b} := ⟨⟨hq.choose, hq.choose_spec⟩⟩
  rw [iSup_subtype', iSup_subtype']
  have hB := (hg hB_ne.some.val hB_ne.some.property).trans (le_iSup
      (fun j : {b // q b} ↦ g j.val) hB_ne.some)
  refine (ereal_iSup_add_le (fun u : {a // p a} ↦ hf u.val u.property) hB).trans
    (iSup_le fun ⟨a, ha⟩ ↦ le_iSup₂_of_le a ha ?_)
  change f a + (⨆ j : {b // q b}, g j.val) ≤ _; rw [add_comm]
  exact (ereal_iSup_add_le (fun v : {b // q b} ↦ hg v.val v.property) (hf a ha)).trans
    (iSup_le fun ⟨b, hb⟩ ↦ le_iSup₂_of_le b hb (by rw [add_comm]))

private lemma ereal_le_of_forall_gt {a b : EReal} (hb0 : 0 ≤ b)
    (h : ∀ β : ℝ, b < (β : EReal) → a ≤ (β : EReal)) : a ≤ b := by
  induction b with
  | bot => exact absurd hb0 (not_le_of_gt EReal.bot_lt_zero)
  | top => exact le_top
  | coe r =>
    induction a with
    | bot => exact bot_le
    | top =>
      exact absurd (h (r + 1) (EReal.coe_lt_coe_iff.mpr (by linarith)))
        (not_le_of_gt (EReal.coe_lt_top _))
    | coe s =>
      exact EReal.coe_le_coe_iff.mpr <| le_of_forall_pos_le_add fun ε hε ↦
        EReal.coe_le_coe_iff.mp (h (r + ε) (EReal.coe_lt_coe_iff.mpr (by linarith)))

private lemma coverMincard_iterate_le_mul {X : Type*} (T : X → X) (F : Set X) (U : SetRel X X)
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) : coverMincard (T^[k]) F U m ≤ coverMincard T F U (k * m) :=
  biInf_mono fun _ hs _ hx ↦ let ⟨y, hy, hxy⟩ := hs hx
    ⟨y, hy, mem_dynEntourage.mpr fun j hj ↦ Function.iterate_mul T k j ▸
      (mem_dynEntourage.mp hxy) (k * j) (Nat.mul_lt_mul_of_pos_left hj hk)⟩

private lemma coverMincard_iterate_dynEntourage {X : Type*} (T : X → X) (F : Set X) (U : SetRel X X)
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    coverMincard (T^[k]) F (dynEntourage T U k) m = coverMincard T F U (k * m) := by
  have hdyn : dynEntourage (T^[k]) (dynEntourage T U k) m = dynEntourage T U (k * m) := by
    ext ⟨x, y⟩; simp only [mem_dynEntourage, ← Function.iterate_mul]
    refine ⟨fun h i hi ↦ ?_, fun h j hj r hr ↦ ?_⟩
    · have hxy := h (i / k) (Nat.div_lt_of_lt_mul hi) (i % k) (Nat.mod_lt i hk)
      rwa [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.mod_add_div i k] at hxy
    · rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
      exact h (r + k * j) ((Nat.add_lt_add_right hr _).trans_le
        ((by ring : k + k * j = k * (j + 1)).trans_le (Nat.mul_le_mul_left k hj)))
  simp only [coverMincard, IsDynCoverOf, hdyn]

private lemma restrict_iterate_eq {X : Type*} {T : X → X} {G : Set X} (hG : MapsTo T G G) :
    ∀ k : ℕ, (hG.restrict T G G)^[k] = (hG.iterate k).restrict (T^[k]) G G
  | 0 => rfl
  | m + 1 => by ext x; simp only [Function.iterate_succ_apply', MapsTo.val_restrict_apply]
                rw [congr_arg Subtype.val (congr_fun (restrict_iterate_eq hG m) x),
                  MapsTo.val_restrict_apply]

section UniformIterate

variable {X : Type*} [UniformSpace X]

/-- The zero-th iterate $T^{[0]} = \mathrm{id}_X$ has topological entropy $-\infty$ (`⊥`) on `∅`. -/
theorem coverEntropy_iterate_zero_empty (T : X → X) : coverEntropy (T^[0]) (∅ : Set X) = ⊥ :=
  coverEntropy_empty

/-- Nonempty totally bounded subsets have zero topological entropy under $T^{[0]}$. -/
theorem coverEntropy_iterate_zero_of_totallyBounded (T : X → X) {F : Set X} (hF : F.Nonempty)
    (htb : TotallyBounded F) : coverEntropy (T^[0]) F = 0 :=
  coverEntropy_id_of_totallyBounded hF htb

/-- Nonempty totally bounded subsets have zero lower topological entropy under $T^{[0]}$. -/
theorem coverEntropyInf_iterate_zero_of_totallyBounded (T : X → X) {F : Set X} (hF : F.Nonempty)
    (htb : TotallyBounded F) : coverEntropyInf (T^[0]) F = 0 := by
  rw [coverEntropyInf_eq_coverEntropy (T^[0]) (by simpa using mapsTo_id F)]
  exact coverEntropy_iterate_zero_of_totallyBounded T hF htb

/-- Every singleton $\{x\} \subseteq X$ has zero topological entropy under any $T : X \to X$. -/
theorem coverEntropy_singleton (T : X → X) (x : X) : coverEntropy T {x} = 0 := by
  refine le_antisymm (iSup₂_le fun (U : SetRel X X) (hU : U ∈ 𝓤 X) ↦ ?_)
    (coverEntropy_nonneg T (singleton_nonempty x)); have : U.IsRefl := isRefl_of_mem_uniformity hU
  refine (expGrowthSup_le_of_eventually_le (b := 1) one_ne_top ?_).trans_eq
    (expGrowthSup_const one_ne_zero one_ne_top); filter_upwards [eventually_ge_atTop 1] with n _
  have hcov : IsDynCoverOf T {x} U n ({x} : Finset X) := by
    rintro y rfl; exact ⟨y, Finset.mem_coe.mpr (Finset.mem_singleton_self y), SetRel.rfl _⟩
  simpa using ENat.toENNReal_mono hcov.coverMincard_le_card

/-- Every singleton $\{x\} \subseteq X$ has zero lower topological entropy under $T : X \to X$. -/
theorem coverEntropyInf_singleton (T : X → X) (x : X) : coverEntropyInf T {x} = 0 :=
  le_antisymm ((coverEntropyInf_le_coverEntropy T {x}).trans_eq (coverEntropy_singleton T x))
    (coverEntropyInf_nonneg T (singleton_nonempty x))

/-- Nonempty finite subsets $F \subseteq X$ have zero topological entropy under $T : X \to X$. -/
theorem coverEntropy_of_finite (T : X → X) {F : Set X} (hF : F.Nonempty) (hfin : F.Finite) :
    coverEntropy T F = 0 := by
  have : Finite F := hfin.to_subtype; have : Nonempty F := hF.to_subtype
  rw [show F = ⋃ z : F, ({(z : X)} : Set X) by ext y; simp, coverEntropy_iUnion_of_finite]
  simp [coverEntropy_singleton]

/-- Every finite subset $F \subseteq X$ has nonpositive topological entropy under $T : X \to X$. -/
theorem coverEntropy_le_zero_of_finite (T : X → X) {F : Set X} (hfin : F.Finite) :
    coverEntropy T F ≤ 0 :=
  F.eq_empty_or_nonempty.elim (fun h ↦ by simp [h]) fun hF ↦ (coverEntropy_of_finite T hF hfin).le

/-- Universal iterate upper bound ($k \ge 1$) for `coverEntropy`. -/
theorem coverEntropy_iterate_le (T : X → X) (F : Set X) {k : ℕ} (hk : 1 ≤ k) :
    coverEntropy (T^[k]) F ≤ (k : EReal) * coverEntropy T F := by
  refine iSup₂_le fun (U : SetRel X X) (hU : U ∈ 𝓤 X) ↦ ?_
  have hmono : Monotone fun n ↦ (coverMincard T F U n).toENNReal :=
    fun _ _ hmn ↦ ENat.toENNReal_mono (coverMincard_monotone_time T F U hmn)
  have h1 : coverEntropyEntourage (T^[k]) F U ≤
      expGrowthSup fun m ↦ (coverMincard T F U (k * m)).toENNReal :=
    expGrowthSup_monotone fun m ↦ ENat.toENNReal_mono (coverMincard_iterate_le_mul T F U hk m)
  exact (h1.trans_eq (hmono.expGrowthSup_comp_mul (Nat.one_le_iff_ne_zero.mp hk))).trans
    (mul_le_mul_of_nonneg_left (coverEntropyEntourage_le_coverEntropy T F hU) (Nat.cast_nonneg' k))

/-- Universal iterate upper bound for lower topological entropy ($k \ge 1$). -/
theorem coverEntropyInf_iterate_le (T : X → X) (F : Set X) {k : ℕ} (hk : 1 ≤ k) :
    coverEntropyInf (T^[k]) F ≤ (k : EReal) * coverEntropyInf T F := by
  refine iSup₂_le fun (U : SetRel X X) (hU : U ∈ 𝓤 X) ↦ ?_
  have hmono : Monotone fun n ↦ (coverMincard T F U n).toENNReal :=
    fun _ _ hmn ↦ ENat.toENNReal_mono (coverMincard_monotone_time T F U hmn)
  have h1 : coverEntropyInfEntourage (T^[k]) F U ≤
      expGrowthInf fun m ↦ (coverMincard T F U (k * m)).toENNReal :=
    expGrowthInf_monotone fun m ↦ ENat.toENNReal_mono (coverMincard_iterate_le_mul T F U hk m)
  exact (h1.trans_eq (hmono.expGrowthInf_comp_mul (Nat.one_le_iff_ne_zero.mp hk))).trans
    (mul_le_mul_of_nonneg_left (coverEntropyInfEntourage_le_coverEntropyInf T F hU)
      (Nat.cast_nonneg' k))

/-- Exact iterate power formula for topological entropy under global uniform continuity. -/
theorem coverEntropy_iterate {T : X → X} (hT : UniformContinuous T) (F : Set X) {k : ℕ}
    (hk : 1 ≤ k) : coverEntropy (T^[k]) F = (k : EReal) * coverEntropy T F :=
  le_antisymm (coverEntropy_iterate_le T F hk) <| ereal_mul_biSup_le hk fun (U : SetRel X X) hU ↦ by
    have hmono : Monotone fun n ↦ (coverMincard T F U n).toENNReal :=
      fun _ _ hmn ↦ ENat.toENNReal_mono (coverMincard_monotone_time T F U hmn)
    refine (?_ : (k : EReal) * coverEntropyEntourage T F U =
        coverEntropyEntourage (T^[k]) F (dynEntourage T U k)).trans_le
      (coverEntropyEntourage_le_coverEntropy (T^[k]) F (dynEntourage_mem_uniformity hT hU k))
    simp only [coverEntropyEntourage, coverMincard_iterate_dynEntourage T F U hk,
      hmono.expGrowthSup_comp_mul (Nat.one_le_iff_ne_zero.mp hk)]

/-- Exact iterate power formula for lower topological entropy under global uniform continuity. -/
theorem coverEntropyInf_iterate {T : X → X} (hT : UniformContinuous T) (F : Set X) {k : ℕ}
    (hk : 1 ≤ k) : coverEntropyInf (T^[k]) F = (k : EReal) * coverEntropyInf T F :=
  le_antisymm (coverEntropyInf_iterate_le T F hk) <|
    ereal_mul_biSup_le hk fun (U : SetRel X X) hU ↦ by
      have hmono : Monotone fun n ↦ (coverMincard T F U n).toENNReal :=
        fun _ _ hmn ↦ ENat.toENNReal_mono (coverMincard_monotone_time T F U hmn)
      refine (?_ : (k : EReal) * coverEntropyInfEntourage T F U =
          coverEntropyInfEntourage (T^[k]) F (dynEntourage T U k)).trans_le
        (coverEntropyInfEntourage_le_coverEntropyInf (T^[k]) F
          (dynEntourage_mem_uniformity hT hU k))
      simp only [coverEntropyInfEntourage, coverMincard_iterate_dynEntourage T F U hk,
        hmono.expGrowthInf_comp_mul (Nat.one_le_iff_ne_zero.mp hk)]

/-- Local iterate power formula on a $T$-invariant superset $G \supseteq F$. -/
theorem coverEntropy_iterate_of_uniformContinuousOn {T : X → X} {F G : Set X}
    (hT : UniformContinuousOn T G) (hFG : F ⊆ G) (hG : MapsTo T G G) {k : ℕ} (hk : 1 ≤ k) :
    coverEntropy (T^[k]) F = (k : EReal) * coverEntropy T F := by
  have hT_res : UniformContinuous (hG.restrict T G G) :=
    (uniformContinuousOn_iff_restrict.mp hT).subtype_mk fun x ↦ hG x.property
  rw [← coverEntropy_restrict_subset hFG (hG.iterate k), ← restrict_iterate_eq hG k,
    coverEntropy_iterate hT_res (Subtype.val ⁻¹' F) hk, coverEntropy_restrict_subset hFG hG]

/-- Local lower-entropy iterate power formula on a $T$-invariant superset $G \supseteq F$. -/
theorem coverEntropyInf_iterate_of_uniformContinuousOn {T : X → X} {F G : Set X}
    (hT : UniformContinuousOn T G) (hFG : F ⊆ G) (hG : MapsTo T G G) {k : ℕ} (hk : 1 ≤ k) :
    coverEntropyInf (T^[k]) F = (k : EReal) * coverEntropyInf T F := by
  have hT_res : UniformContinuous (hG.restrict T G G) :=
    (uniformContinuousOn_iff_restrict.mp hT).subtype_mk fun x ↦ hG x.property
  rw [← coverEntropyInf_restrict_subset hFG (hG.iterate k), ← restrict_iterate_eq hG k,
    coverEntropyInf_iterate hT_res (Subtype.val ⁻¹' F) hk, coverEntropyInf_restrict_subset hFG hG]

/-- Compact-space iterate power formula for continuous $T : X \to X$ and $k \ge 1$. -/
theorem coverEntropy_iterate_of_compactSpace [CompactSpace X] {T : X → X} (hT : Continuous T)
    (F : Set X) {k : ℕ} (hk : 1 ≤ k) : coverEntropy (T^[k]) F = (k : EReal) * coverEntropy T F :=
  coverEntropy_iterate (CompactSpace.uniformContinuous_of_continuous hT) F hk

private lemma iterate_uniformEquiv_image {e : X ≃ᵤ X} {F : Set X} (hF : e '' F = F) :
    ∀ k : ℕ, e^[k] '' F = F
  | 0 => image_id F
  | k + 1 => by rw [Function.iterate_succ', Set.image_comp, iterate_uniformEquiv_image hF k, hF]

/-- Exact fixed-scale net cardinality symmetry for $e : X \simeq_u X$ on $e(F) = F$. -/
theorem netMaxcard_uniformEquiv_symm (e : X ≃ᵤ X) {F : Set X} (hF : e '' F = F)
    (U : SetRel X X) (n : ℕ) : netMaxcard e.symm F U n = netMaxcard e F U n := by
  classical
  have hF_symm : e.symm '' F = F := by conv_lhs => rw [← hF]; exact e.toEquiv.symm_image_image F
  suffices hle : ∀ (f : X ≃ᵤ X), f '' F = F → netMaxcard f F U n ≤ netMaxcard f.symm F U n from
    le_antisymm (hle e.symm hF_symm) (hle e hF); intro f hf; rcases n.eq_zero_or_pos with rfl | hn
  · exact F.eq_empty_or_nonempty.elim (fun h ↦ by simp [h]) fun hFne ↦ by
      rw [netMaxcard_zero f hFne U, netMaxcard_zero f.symm hFne U]
  refine iSup₂_le fun s hs ↦ ?_; let g : X → X := f^[n - 1]
  have key (w : X) (k : ℕ) (hk : k < n) : f.symm^[k] (g w) = f^[n - 1 - k] w := by
    have h1 : f.symm^[k] (f^[k + (n - 1 - k)] w) = f^[n - 1 - k] w := by
      rw [Function.iterate_add_apply]; exact (Function.LeftInverse.iterate f.left_inv k) _
    simpa only [g, show k + (n - 1 - k) = n - 1 by omega] using h1
  have hrel (x y : X) : (x, y) ∈ dynEntourage f U n ↔ (g x, g y) ∈ dynEntourage f.symm U n := by
    simp only [mem_dynEntourage]; refine ⟨fun h k hk ↦ ?_, fun h j hj ↦ ?_⟩
    · rw [key x k hk, key y k hk]; exact h (n - 1 - k) (by omega)
    · have h1 := h (n - 1 - j) (by omega)
      rwa [key x (n - 1 - j) (by omega), key y (n - 1 - j) (by omega),
        show n - 1 - (n - 1 - j) = j by omega] at h1
  have hs' : IsDynNetIn f.symm F U n ↑(s.image g) := by
    rw [Finset.coe_image]
    refine ⟨(image_mono hs.1).trans_eq (iterate_uniformEquiv_image hf (n - 1)), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne; refine Set.disjoint_left.mpr fun z hzx hzy ↦ ?_
    obtain ⟨w, rfl⟩ := f.surjective.iterate (n - 1) z
    exact Set.disjoint_left.mp (hs.2 hx hy fun h ↦ hne (congrArg g h))
      ((hrel x w).mpr hzx) ((hrel y w).mpr hzy)
  rw [← Finset.card_image_of_injective s (f.injective.iterate (n - 1))]
  exact hs'.card_le_netMaxcard

/-- Inversion symmetry for topological entropy of $e : X \simeq_u X$ on $e(F) = F$. -/
theorem coverEntropy_uniformEquiv_symm (e : X ≃ᵤ X) {F : Set X} (hF : e '' F = F) :
    coverEntropy e.symm F = coverEntropy e F := by
  rw [coverEntropy_eq_iSup_netEntropyEntourage, coverEntropy_eq_iSup_netEntropyEntourage]
  exact biSup_congr fun U _ ↦ by simp only [netEntropyEntourage, netMaxcard_uniformEquiv_symm e hF]

/-- Inversion symmetry for lower topological entropy of $e : X \simeq_u X$ on $e(F) = F$. -/
theorem coverEntropyInf_uniformEquiv_symm (e : X ≃ᵤ X) {F : Set X} (hF : e '' F = F) :
    coverEntropyInf e.symm F = coverEntropyInf e F := by
  rw [coverEntropyInf_eq_iSup_netEntropyInfEntourage,
    coverEntropyInf_eq_iSup_netEntropyInfEntourage]; exact biSup_congr fun U _ ↦ by
    simp only [netEntropyInfEntourage, netMaxcard_uniformEquiv_symm e hF]

/-- Global inversion symmetry on `Set.univ` for any uniform equivalence $e : X \simeq_u X$. -/
theorem coverEntropy_uniformEquiv_symm_univ (e : X ≃ᵤ X) :
    coverEntropy e.symm Set.univ = coverEntropy e Set.univ :=
  coverEntropy_uniformEquiv_symm e (by rw [image_univ, e.range_coe])

/-- Compact-space homeomorphism inversion symmetry ($e(F) = F$). -/
theorem coverEntropy_homeomorph_symm_of_compactSpace [CompactSpace X] (e : X ≃ₜ X) {F : Set X}
    (hF : e '' F = F) : coverEntropy e.symm F = coverEntropy e F :=
  coverEntropy_uniformEquiv_symm ⟨e.toEquiv,
    CompactSpace.uniformContinuous_of_continuous e.continuous,
    CompactSpace.uniformContinuous_of_continuous e.continuous_symm⟩ hF

/-- Compact-space homeomorphism inversion symmetry for lower topological entropy ($e(F) = F$). -/
theorem coverEntropyInf_homeomorph_symm_of_compactSpace [CompactSpace X] (e : X ≃ₜ X) {F : Set X}
    (hF : e '' F = F) : coverEntropyInf e.symm F = coverEntropyInf e F :=
  coverEntropyInf_uniformEquiv_symm ⟨e.toEquiv,
    CompactSpace.uniformContinuous_of_continuous e.continuous,
    CompactSpace.uniformContinuous_of_continuous e.continuous_symm⟩ hF

/-- Nonzero integer-power formula for $e : X \simeq_u X$ ($m \neq 0$). -/
theorem coverEntropy_zpow_ne_zero (e : X ≃ᵤ X) {m : ℤ} (hm : m ≠ 0) :
    coverEntropy (⇑(e.toEquiv ^ m)) Set.univ = (m.natAbs : EReal) * coverEntropy e Set.univ := by
  cases m with
  | ofNat k =>
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h ↦ hm (by simp [h])
    change coverEntropy (⇑(e.toEquiv ^ (k : ℤ))) Set.univ =
      ((k : ℤ).natAbs : EReal) * coverEntropy e Set.univ
    rw [show ⇑(e.toEquiv ^ (k : ℤ)) = (⇑e)^[k] by rw [zpow_natCast, Equiv.Perm.coe_pow]; rfl,
      Int.natAbs_natCast]; exact coverEntropy_iterate e.uniformContinuous Set.univ hk
  | negSucc k =>
    rw [show ⇑(e.toEquiv ^ Int.negSucc k) = (⇑e.symm)^[k + 1] by
        rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow, Equiv.Perm.inv_def]; rfl,
      Int.natAbs_negSucc, coverEntropy_iterate e.symm.uniformContinuous Set.univ (Nat.succ_pos k),
      coverEntropy_uniformEquiv_symm_univ e]

/-- Full $\mathbb{Z}$-power formula for $e : X \simeq_u X$ on nonempty totally bounded $X$. -/
theorem coverEntropy_zpow_of_totallyBounded [Nonempty X] (htb : TotallyBounded (Set.univ : Set X))
    (e : X ≃ᵤ X) (m : ℤ) :
    coverEntropy (⇑(e.toEquiv ^ m)) Set.univ = (m.natAbs : EReal) * coverEntropy e Set.univ := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [show ⇑(e.toEquiv ^ (0 : ℤ)) = (⇑e)^[0] from rfl, Int.natAbs_zero, Nat.cast_zero, zero_mul]
    exact coverEntropy_iterate_zero_of_totallyBounded e Set.univ_nonempty htb
  · exact coverEntropy_zpow_ne_zero e hm

end UniformIterate

/-- Dynamical entourages commute with Cartesian products. -/
theorem dynEntourage_prodMap_entourageProd {X Y : Type*} (S : X → X) (T : Y → Y)
    (U : SetRel X X) (V : SetRel Y Y) (n : ℕ) : dynEntourage (Prod.map S T) (entourageProd U V) n =
      entourageProd (dynEntourage S U n) (dynEntourage T V n) := by
  ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
  simp only [mem_dynEntourage, mem_entourageProd, Prod.map_iterate, Prod.map_apply, forall_and]

private lemma isDynNetIn_prod {X Y : Type*} {S : X → X} {T : Y → Y} {F : Set X} {G : Set Y}
    {U : SetRel X X} {V : SetRel Y Y} {n : ℕ} {s₁ : Set X} {s₂ : Set Y}
    (hs₁ : IsDynNetIn S F U n s₁) (hs₂ : IsDynNetIn T G V n s₂) :
    IsDynNetIn (Prod.map S T) (F ×ˢ G) (entourageProd U V) n (s₁ ×ˢ s₂) := by
  refine ⟨prod_mono hs₁.1 hs₂.1, fun ⟨x₁, y₁⟩ hxy₁ ⟨x₂, y₂⟩ hxy₂ hne ↦
    Set.disjoint_left.mpr fun ⟨z, w⟩ hzw₁ hzw₂ ↦ hne ?_⟩
  simp only [SetRel.mem_ball, SetRel.mem_inv, dynEntourage_prodMap_entourageProd,
    mem_entourageProd] at hzw₁ hzw₂; exact Prod.ext
    (by by_contra hx; exact Set.disjoint_left.mp (hs₁.2 hxy₁.1 hxy₂.1 hx) hzw₁.1 hzw₂.1)
    (by by_contra hy; exact Set.disjoint_left.mp (hs₂.2 hxy₁.2 hxy₂.2 hy) hzw₁.2 hzw₂.2)

/-- Supermultiplicativity of maximal dynamical net cardinalities across Cartesian products. -/
theorem netMaxcard_mul_le_prod {X Y : Type*} (S : X → X) (T : Y → Y) (F : Set X) (G : Set Y)
    (U : SetRel X X) (V : SetRel Y Y) (n : ℕ) : netMaxcard S F U n * netMaxcard T G V n ≤
      netMaxcard (Prod.map S T) (F ×ˢ G) (entourageProd U V) n := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hF; · simp
  rcases G.eq_empty_or_nonempty with rfl | hG; · simp
  rcases eq_top_or_lt_top (netMaxcard S F U n) with hS | hS
  · rw [hS, ENat.top_mul ((netMaxcard_eq_zero_iff T G V n).not.mpr hG.ne_empty),
      top_le_iff, netMaxcard_infinite_iff]; obtain ⟨y₀, hy₀⟩ := hG; intro k
    obtain ⟨s₁, hs₁, hk⟩ := (netMaxcard_infinite_iff S F U n).mp hS k; exact ⟨s₁ ×ˢ {y₀}, by
      rw [Finset.coe_product, Finset.coe_singleton]
      exact isDynNetIn_prod hs₁ (isDynNetIn_singleton T V n hy₀), by simpa using hk⟩
  rcases eq_top_or_lt_top (netMaxcard T G V n) with hT | hT
  · rw [hT, ENat.mul_top ((netMaxcard_eq_zero_iff S F U n).not.mpr hF.ne_empty),
      top_le_iff, netMaxcard_infinite_iff]; obtain ⟨x₀, hx₀⟩ := hF; intro k
    obtain ⟨s₂, hs₂, hk⟩ := (netMaxcard_infinite_iff T G V n).mp hT k; exact ⟨{x₀} ×ˢ s₂, by
      rw [Finset.coe_product, Finset.coe_singleton]
      exact isDynNetIn_prod (isDynNetIn_singleton S U n hx₀) hs₂, by simpa using hk⟩
  obtain ⟨s₁, hs₁, hcard₁⟩ := (netMaxcard_finite_iff S F U n).mp hS
  obtain ⟨s₂, hs₂, hcard₂⟩ := (netMaxcard_finite_iff T G V n).mp hT
  have hnet : IsDynNetIn (Prod.map S T) (F ×ˢ G) (entourageProd U V) n ↑(s₁ ×ˢ s₂) := by
    rw [Finset.coe_product]; exact isDynNetIn_prod hs₁ hs₂
  rw [← hcard₁, ← hcard₂, ← Nat.cast_mul, ← Finset.card_product]; exact hnet.card_le_netMaxcard

/-- Submultiplicativity of minimal dynamical cover cardinalities across Cartesian products. -/
theorem coverMincard_prod_le_mul {X Y : Type*} (S : X → X) (T : Y → Y) (F : Set X) (G : Set Y)
    (U : SetRel X X) (V : SetRel Y Y) (n : ℕ) :
    coverMincard (Prod.map S T) (F ×ˢ G) (entourageProd U V) n ≤
      coverMincard S F U n * coverMincard T G V n := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hF; · simp
  rcases G.eq_empty_or_nonempty with rfl | hG; · simp
  rcases eq_top_or_lt_top (coverMincard S F U n) with hS | hS
  · rw [hS, ENat.top_mul ((coverMincard_eq_zero_iff T G V n).not.mpr hG.ne_empty)]; exact le_top
  rcases eq_top_or_lt_top (coverMincard T G V n) with hT | hT
  · rw [hT, ENat.mul_top ((coverMincard_eq_zero_iff S F U n).not.mpr hF.ne_empty)]; exact le_top
  obtain ⟨c₁, hc₁, hcard₁⟩ := (coverMincard_finite_iff S F U n).mp hS
  obtain ⟨c₂, hc₂, hcard₂⟩ := (coverMincard_finite_iff T G V n).mp hT
  rw [← hcard₁, ← hcard₂, ← Nat.cast_mul, ← Finset.card_product]
  refine IsDynCoverOf.coverMincard_le_card fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_
  obtain ⟨z, hz, hxz⟩ := hc₁ hx; obtain ⟨w, hw, hyw⟩ := hc₂ hy
  exact ⟨(z, w), by rw [Finset.coe_product]; exact ⟨hz, hw⟩,
    by simp only [dynEntourage_prodMap_entourageProd, mem_entourageProd]; exact ⟨hxz, hyw⟩⟩

private lemma toENNReal_netMaxcard_mul_le {X Y : Type*} (S : X → X) (T : Y → Y) (F : Set X)
    (G : Set Y) (U : SetRel X X) (V : SetRel Y Y) :
    ((fun n ↦ (netMaxcard S F U n).toENNReal) * fun n ↦ (netMaxcard T G V n).toENNReal) ≤
      fun n ↦ (netMaxcard (Prod.map S T) (F ×ˢ G) (entourageProd U V) n).toENNReal := fun n ↦ by
  rw [Pi.mul_apply, ← ENat.toENNReal_mul]; exact ENat.toENNReal_mono (netMaxcard_mul_le_prod ..)

section UniformProduct

variable {X Y : Type*} [UniformSpace X] [UniformSpace Y]

/-- Lower product inequality for lower topological entropy of nonempty subsets. -/
theorem le_coverEntropyInf_prod (S : X → X) (T : Y → Y) {F : Set X} {G : Set Y}
    (hF : F.Nonempty) (hG : G.Nonempty) :
    coverEntropyInf S F + coverEntropyInf T G ≤ coverEntropyInf (Prod.map S T) (F ×ˢ G) := by
  rw [coverEntropyInf_eq_iSup_netEntropyInfEntourage S F,
    coverEntropyInf_eq_iSup_netEntropyInfEntourage T G]
  refine (ereal_biSup_add_biSup_le ⟨Set.univ, Filter.univ_mem⟩ ⟨Set.univ, Filter.univ_mem⟩
    (fun U _ ↦ netEntropyInfEntourage_nonneg S hF U)
    (fun V _ ↦ netEntropyInfEntourage_nonneg T hG V)).trans
    (iSup₂_le fun U hU ↦ iSup₂_le fun V hV ↦ ?_)
  exact (le_expGrowthInf_mul.trans (expGrowthInf_monotone
    (toENNReal_netMaxcard_mul_le S T F G U V))).trans
    (netEntropyInfEntourage_le_coverEntropyInf _ _ (entourageProd_mem_uniformity hU hV))

/-- Mixed lower product inequality (left upper + right lower) for nonempty subsets. -/
theorem le_coverEntropy_prod_left (S : X → X) (T : Y → Y) {F : Set X} {G : Set Y}
    (hF : F.Nonempty) (hG : G.Nonempty) :
    coverEntropy S F + coverEntropyInf T G ≤ coverEntropy (Prod.map S T) (F ×ˢ G) := by
  rw [coverEntropy_eq_iSup_netEntropyEntourage S F,
    coverEntropyInf_eq_iSup_netEntropyInfEntourage T G]
  refine (ereal_biSup_add_biSup_le ⟨Set.univ, Filter.univ_mem⟩ ⟨Set.univ, Filter.univ_mem⟩
    (fun U _ ↦ netEntropyEntourage_nonneg S hF U)
    (fun V _ ↦ netEntropyInfEntourage_nonneg T hG V)).trans
    (iSup₂_le fun U hU ↦ iSup₂_le fun V hV ↦ ?_)
  exact (le_expGrowthSup_mul.trans (expGrowthSup_monotone
    (toENNReal_netMaxcard_mul_le S T F G U V))).trans
    (netEntropyEntourage_le_coverEntropy _ _ (entourageProd_mem_uniformity hU hV))

/-- Mixed lower product inequality (left lower + right upper) for nonempty subsets. -/
theorem le_coverEntropy_prod_right (S : X → X) (T : Y → Y) {F : Set X} {G : Set Y}
    (hF : F.Nonempty) (hG : G.Nonempty) :
    coverEntropyInf S F + coverEntropy T G ≤ coverEntropy (Prod.map S T) (F ×ˢ G) := by
  rw [coverEntropyInf_eq_iSup_netEntropyInfEntourage S F,
    coverEntropy_eq_iSup_netEntropyEntourage T G]
  refine (ereal_biSup_add_biSup_le ⟨Set.univ, Filter.univ_mem⟩ ⟨Set.univ, Filter.univ_mem⟩
    (fun U _ ↦ netEntropyInfEntourage_nonneg S hF U)
    (fun V _ ↦ netEntropyEntourage_nonneg T hG V)).trans
    (iSup₂_le fun U hU ↦ iSup₂_le fun V hV ↦ ?_)
  exact (le_expGrowthSup_mul'.trans (expGrowthSup_monotone
    (toENNReal_netMaxcard_mul_le S T F G U V))).trans
    (netEntropyEntourage_le_coverEntropy _ _ (entourageProd_mem_uniformity hU hV))

/-- Upper product subadditivity for topological entropy of nonempty subsets. -/
theorem coverEntropy_prod_le (S : X → X) (T : Y → Y) {F : Set X} {G : Set Y}
    (hF : F.Nonempty) (hG : G.Nonempty) :
    coverEntropy (Prod.map S T) (F ×ˢ G) ≤ coverEntropy S F + coverEntropy T G := by
  rw [coverEntropy_eq_iSup_basis ((𝓤 X).basis_sets.uniformity_prod (𝓤 Y).basis_sets)]
  refine iSup₂_le fun ⟨U, V⟩ ⟨hU, hV⟩ ↦ ?_
  have hS_bot := (lt_of_lt_of_le EReal.bot_lt_zero (coverEntropyEntourage_nonneg S hF U)).ne'
  have hT_bot := (lt_of_lt_of_le EReal.bot_lt_zero (coverEntropyEntourage_nonneg T hG V)).ne'
  refine ((expGrowthSup_monotone fun n ↦ ?_).trans
    (expGrowthSup_mul_le (.inl hS_bot) (.inr hT_bot))).trans
    (add_le_add (coverEntropyEntourage_le_coverEntropy S F hU)
      (coverEntropyEntourage_le_coverEntropy T G hV))
  rw [Pi.mul_apply, ← ENat.toENNReal_mul]; exact ENat.toENNReal_mono (coverMincard_prod_le_mul ..)

/-- Exact product additivity when either $S(F) \subseteq F$ or $T(G) \subseteq G$. -/
theorem coverEntropy_prod_eq (S : X → X) (T : Y → Y) {F : Set X} {G : Set Y}
    (hF : F.Nonempty) (hG : G.Nonempty) (hinv : MapsTo S F F ∨ MapsTo T G G) :
    coverEntropy (Prod.map S T) (F ×ˢ G) = coverEntropy S F + coverEntropy T G :=
  le_antisymm (coverEntropy_prod_le S T hF hG) <| hinv.elim
    (fun hS ↦ coverEntropyInf_eq_coverEntropy S hS ▸ le_coverEntropy_prod_right S T hF hG)
    (fun hT ↦ coverEntropyInf_eq_coverEntropy T hT ▸ le_coverEntropy_prod_left S T hF hG)

/-- Exact product additivity for lower topological entropy when both $F$ and $G$ are invariant. -/
theorem coverEntropyInf_prod_eq (S : X → X) (T : Y → Y) {F : Set X} {G : Set Y}
    (hF : F.Nonempty) (hG : G.Nonempty) (hS : MapsTo S F F) (hT : MapsTo T G G) :
    coverEntropyInf (Prod.map S T) (F ×ˢ G) = coverEntropy S F + coverEntropy T G := by
  rw [coverEntropyInf_eq_coverEntropy (Prod.map S T) (hS.prodMap hT)]
  exact coverEntropy_prod_eq S T hF hG (Or.inl hS)

/-- Global product additivity on nonempty uniform spaces (`Set.univ`). -/
theorem coverEntropy_prod_univ [Nonempty X] [Nonempty Y] (S : X → X) (T : Y → Y) :
    coverEntropy (Prod.map S T) Set.univ = coverEntropy S Set.univ + coverEntropy T Set.univ := by
  rw [← univ_prod_univ]
  exact coverEntropy_prod_eq S T Set.univ_nonempty Set.univ_nonempty (Or.inl (mapsTo_univ S _))

end UniformProduct

private lemma expGrowthSup_poly_mul_pow_le {L s N : ℕ} {β : ℝ} (hN : 1 ≤ N) (hs : 1 ≤ s)
    (hcard : (s : ℝ) ≤ Real.exp (β * N)) : expGrowthSup (fun n : ℕ ↦
      (((n / N + L + 2) ^ (L + 1) * s ^ (n / N + 1) : ℕ) : ℝ≥0∞)) ≤ (β : EReal) := by
  have hβ0 : 0 ≤ β := nonneg_of_mul_nonneg_left (Real.exp_le_exp.mp
    (Real.exp_zero.trans_le ((by exact_mod_cast hs : (1 : ℝ) ≤ s).trans hcard)))
    (Nat.cast_pos.mpr hN); rw [expGrowthSup_le_iff]; intro c hc; induction c with
  | bot => exact absurd hc not_lt_bot
  | top => filter_upwards [eventually_ge_atTop 1] with n hn
           rw [EReal.top_mul_of_pos (Nat.cast_pos'.mpr hn), EReal.exp_top]; exact le_top
  | coe γ =>
    let δ := (γ - β) / (L + 1 : ℕ)
    have hδ : 0 < δ := div_pos (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hc)) (by positivity)
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 * (L + 3) * (s : ℝ) / δ ^ 2)
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
    have hn1 : 1 ≤ n := le_of_max_le_right hn; have h1 : (L + 3 : ℝ) * s ≤ n * (δ ^ 2 / 2) :=
      (by field_simp : ((L + 3 : ℝ) * s) = (2 * (L + 3) * (s : ℝ) / δ ^ 2) * (δ ^ 2 / 2)).trans_le
        (mul_le_mul_of_nonneg_right (hN₀.trans (by exact_mod_cast le_of_max_le_left hn))
          (by positivity))
    have hbase : ((n / N + L + 2 : ℕ) : ℝ) * s ≤ Real.exp (δ * n) := by
      have hq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ δ * (n : ℝ))
      have hle_n : ((n / N + L + 2 : ℕ) : ℝ) ≤ (L + 3 : ℝ) * n := by
        exact_mod_cast (by have := Nat.div_le_self n N; nlinarith : n / N + L + 2 ≤ (L + 3) * n)
      exact (by nlinarith : ((n / N + L + 2 : ℕ) : ℝ) * s ≤ ((L + 3 : ℝ) * s) * n).trans
        (((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq
          (by ring : n * (δ ^ 2 / 2) * n = (δ * n) ^ 2 / 2)).trans
          (by linarith [show 0 ≤ δ * (n : ℝ) by positivity]))
    have hpoly : (((n / N + L + 2 : ℕ) : ℝ) ^ (L + 1)) * s ≤ Real.exp ((γ - β) * n) := by
      calc (((n / N + L + 2 : ℕ) : ℝ) ^ (L + 1)) * s
          ≤ (((n / N + L + 2 : ℕ) : ℝ) * s) ^ (L + 1) := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left
              (le_self_pow₀ (by exact_mod_cast hs) (Nat.succ_ne_zero L)) (by positivity)
        _ ≤ (Real.exp (δ * n)) ^ (L + 1) := pow_le_pow_left₀ (by positivity) hbase _
        _ = Real.exp ((γ - β) * n) := by rw [← Real.exp_natCast_mul]; congr 1; dsimp [δ]; field_simp
    have hpow : (s : ℝ) ^ (n / N) ≤ Real.exp (β * n) :=
      (pow_le_pow_left₀ (by positivity) hcard _).trans <| by
        rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.mpr <|
          (by push_cast; ring : ((n / N : ℕ) : ℝ) * (β * N) = β * ((N * (n / N) : ℕ) : ℝ)).trans_le
            (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_div_le n N) hβ0)
    rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (((n / N + L + 2) ^ (L + 1) * s ^ (n / N + 1) : ℕ) : ℝ) =
        (((n / N + L + 2 : ℕ) : ℝ) ^ (L + 1) * s) * (s : ℝ) ^ (n / N) by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, pow_succ']; ring]
    exact (mul_le_mul hpoly hpow (by positivity) (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)

private def isCoreSym {α β : Type*} : Option (α ⊕ β) → Bool
  | some (Sum.inl _) => true | _ => false

@[simp] private lemma isCoreSym_none {α β : Type*} : isCoreSym (none : Option (α ⊕ β)) = false :=
  rfl

@[simp] private lemma isCoreSym_inl {α β : Type*} (a : α) :
    isCoreSym (some (Sum.inl a) : Option (α ⊕ β)) = true := rfl

@[simp] private lemma isCoreSym_inr {α β : Type*} (b : β) :
    isCoreSym (some (Sum.inr b) : Option (α ⊕ β)) = false := rfl

private lemma exists_itinerary_orbit {X : Type*} {T : X → X} {V : SetRel X X} {N : ℕ} (hN : 1 ≤ N)
    {s₀ : Finset X} {G : Set X} (hG_cov : ∀ y ∈ G, ∃ z ∈ s₀, y ∈ (dynEntourage T (V ○ V) N).ball z)
    {L : ℕ} {B : Fin L → Set X} (hK_cov : ∀ y, y ∉ G → ∃ ℓ : Fin L, y ∈ B ℓ)
    (hB_wander : ∀ ℓ : Fin L, ∀ w : X, ∀ k₁ k₂ : ℕ, k₁ < k₂ → T^[k₁] w ∈ B ℓ → T^[k₂] w ∉ B ℓ)
    (n : ℕ) : ∃ (pos : X → ℕ → ℕ) (step : X → ℕ → Option (s₀ ⊕ Fin L)),
      (∀ w, pos w 0 = 0) ∧ (∀ w i, step w i = none ↔ n ≤ pos w i) ∧
      (∀ w i, step w i = none → pos w (i + 1) = pos w i) ∧
      (∀ w i {z : s₀}, step w i = some (Sum.inl z) → pos w i < n ∧ pos w (i + 1) = pos w i + N ∧
        T^[pos w i] w ∈ (dynEntourage T (V ○ V) N).ball ↑z) ∧
      (∀ w i {ℓ : Fin L}, step w i = some (Sum.inr ℓ) →
        pos w i < n ∧ pos w (i + 1) = pos w i + 1 ∧ T^[pos w i] w ∈ B ℓ) ∧
      (∀ w, Monotone (pos w)) ∧ (∀ w {i₁ i₂ : ℕ} {ℓ : Fin L},
        step w i₁ = some (Sum.inr ℓ) → step w i₂ = some (Sum.inr ℓ) → i₁ = i₂) ∧
      (∀ w m, ((Finset.range m).filter (fun i ↦ isCoreSym (step w i))).card * N ≤ pos w m) ∧
      (∀ w, n ≤ pos w (n / N + 1 + L)) := by
  classical
  let stFn (w : X) (t : ℕ) : Option (s₀ ⊕ Fin L) × ℕ :=
    if @decide (n ≤ t) (Nat.decLe n t) then (none, t) else if hG : T^[t] w ∈ G then
      (some (Sum.inl ⟨_, (Classical.choose_spec (hG_cov (T^[t] w) hG)).1⟩), t + N)
    else (some (Sum.inr (Classical.choose (hK_cov (T^[t] w) hG))), t + 1)
  let pos (w : X) : ℕ → ℕ := fun i ↦ Nat.rec 0 (fun _ t ↦ (stFn w t).2) i
  let step (w : X) (i : ℕ) : Option (s₀ ⊕ Fin L) := (stFn w (pos w i)).1
  have hspec (w : X) (i : ℕ) : (step w i = none ∧ n ≤ pos w i ∧ pos w (i + 1) = pos w i) ∨
      (∃ z : s₀, step w i = some (Sum.inl z) ∧ pos w i < n ∧ pos w (i + 1) = pos w i + N ∧
        T^[pos w i] w ∈ (dynEntourage T (V ○ V) N).ball ↑z) ∨
      (∃ ℓ : Fin L, step w i = some (Sum.inr ℓ) ∧ pos w i < n ∧ pos w (i + 1) = pos w i + 1 ∧
        T^[pos w i] w ∈ B ℓ) := by
    have hst (t : ℕ) : ((stFn w t).1 = none ∧ n ≤ t ∧ (stFn w t).2 = t) ∨
        (∃ z : s₀, (stFn w t).1 = some (Sum.inl z) ∧ t < n ∧ (stFn w t).2 = t + N ∧
          T^[t] w ∈ (dynEntourage T (V ○ V) N).ball ↑z) ∨
        (∃ ℓ : Fin L, (stFn w t).1 = some (Sum.inr ℓ) ∧ t < n ∧ (stFn w t).2 = t + 1 ∧
          T^[t] w ∈ B ℓ) := by
      dsimp only [stFn]; cases hdec : @decide (n ≤ t) (Nat.decLe n t)
      · have ht := Nat.lt_of_not_ge (of_decide_eq_false hdec); by_cases hG : T^[t] w ∈ G
        · rw [dite_eq_left_of_eq_true (eq_true hG)]
          exact Or.inr (Or.inl ⟨⟨_, (Classical.choose_spec (hG_cov _ hG)).1⟩,
            rfl, ht, rfl, (Classical.choose_spec (hG_cov _ hG)).2⟩)
        · rw [dite_eq_right_of_eq_false (eq_false hG)]
          exact Or.inr (Or.inr ⟨Classical.choose (hK_cov _ hG),
            rfl, ht, rfl, Classical.choose_spec (hK_cov _ hG)⟩)
      · exact Or.inl ⟨rfl, of_decide_eq_true hdec, rfl⟩
    exact hst (pos w i)
  have hnone (w : X) (i : ℕ) : step w i = none ↔ n ≤ pos w i := by
    rcases hspec w i with ⟨h1, h2, _⟩ | ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ <;>
      simp [h1, h2, not_le_of_gt]
  have hp_none (w : X) (i : ℕ) (h : step w i = none) : pos w (i + 1) = pos w i := by
    rcases hspec w i with ⟨_, _, h3⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> simp_all
  have hp_inl (w : X) (i : ℕ) {z : s₀} (h : step w i = some (Sum.inl z)) :
      pos w i < n ∧ pos w (i + 1) = pos w i + N ∧
        T^[pos w i] w ∈ (dynEntourage T (V ○ V) N).ball ↑z := by
    rcases hspec w i with ⟨h1, _⟩ | ⟨z', h1, h2, h3, h4⟩ | ⟨_, h1, _⟩ <;> simp_all
  have hp_inr (w : X) (i : ℕ) {ℓ : Fin L} (h : step w i = some (Sum.inr ℓ)) :
      pos w i < n ∧ pos w (i + 1) = pos w i + 1 ∧ T^[pos w i] w ∈ B ℓ := by
    rcases hspec w i with ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨ℓ', h1, h2, h3, h4⟩ <;> simp_all
  have hmono (w : X) : Monotone (pos w) := monotone_nat_of_le_succ fun i ↦ by
    rcases hp : step w i with _ | (z | ℓ) <;>
      [rw [hp_none w i hp]; (rw [(hp_inl w i hp).2.1]; omega); (rw [(hp_inr w i hp).2.1]; omega)]
  have hwander (w : X) {i₁ i₂ : ℕ} {ℓ : Fin L}
      (h₁ : step w i₁ = some (Sum.inr ℓ)) (h₂ : step w i₂ = some (Sum.inr ℓ)) : i₁ = i₂ := by
    have hst {a b : ℕ} (hab : a < b) (ha : step w a = some (Sum.inr ℓ)) : pos w a < pos w b :=
      (by rw [(hp_inr w a ha).2.1]; omega : pos w a < pos w (a + 1)).trans_le
        (hmono w (Nat.succ_le_of_lt hab)); exact (lt_trichotomy i₁ i₂).elim
      (fun h ↦ absurd (hp_inr w i₂ h₂).2.2 (hB_wander ℓ w _ _ (hst h h₁) (hp_inr w i₁ h₁).2.2))
      (fun h ↦ h.elim id fun h ↦ absurd (hp_inr w i₁ h₁).2.2
        (hB_wander ℓ w _ _ (hst h h₂) (hp_inr w i₂ h₂).2.2))
  have hcore_le (w : X) (m : ℕ) : ((Finset.range m).filter (fun i ↦ isCoreSym (step w i))).card *
      N ≤ pos w m := by
    induction m with
    | zero => simp [pos]
    | succ m ih =>
      rw [Finset.range_add_one, Finset.filter_insert]; rcases hp : step w m with _ | (z | ℓ)
      · simp only [isCoreSym_none, Bool.false_eq_true, ↓reduceIte, hp_none w m hp]; exact ih
      · simp only [isCoreSym_inl, ↓reduceIte, Finset.mem_filter, Finset.mem_range,
          lt_self_iff_false, false_and, not_false_eq_true, Finset.card_insert_of_notMem,
          Nat.add_mul, one_mul, (hp_inl w m hp).2.1]; exact Nat.add_le_add_right ih N
      · simp only [isCoreSym_inr, Bool.false_eq_true, ↓reduceIte]
        exact ih.trans (by rw [(hp_inr w m hp).2.1]; omega)
  refine ⟨pos, step, fun _ ↦ rfl, hnone, hp_none, hp_inl, hp_inr, hmono, hwander, hcore_le,
    fun w ↦ (le_or_gt n (pos w (n / N + 1 + L))).resolve_right fun hlt ↦ ?_⟩
  have hnq : n < (n / N + 1) * N := by simpa [mul_comm] using Nat.lt_mul_div_succ n hN
  let R := Finset.range (n / N + 1 + L)
  let W := R.filter fun i ↦ match step w i with | some (Sum.inr _) => true | _ => false
  let C := R.filter fun i ↦ isCoreSym (step w i); have hR_sub : R ⊆ C ∪ W := fun i hi ↦ by
    have hact := (hnone w i).not.mpr
      (not_le_of_gt ((hmono w (Finset.mem_range.mp hi).le).trans_lt hlt))
    rw [Finset.mem_union]; rcases hp : step w i with _ | (z | ℓ)
    · exact absurd hp hact
    · exact Or.inl (Finset.mem_filter.mpr ⟨hi, by simp [hp]⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hi, by simp [hp]⟩)
  have hW_card : W.card ≤ L := by
    let f (i : ℕ) : Option (Fin L) := match step w i with | some (Sum.inr ℓ) => some ℓ | _ => none
    have hinj : Set.InjOn f W := fun i₁ hi₁ i₂ hi₂ hf ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hi₁ hi₂
      rcases hp₁ : step w i₁ with _ | (_ | ℓ₁) <;> simp [hp₁] at hi₁
      rcases hp₂ : step w i₂ with _ | (_ | ℓ₂) <;> simp [hp₂] at hi₂
      exact hwander w hp₁ ((by simpa [f, hp₁, hp₂] using hf : ℓ₁ = ℓ₂) ▸ hp₂)
    have hsub : W.image f ⊆ Finset.univ.image some := fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; rw [Finset.mem_filter] at hi
      rcases hp : step w i with _ | (_ | ℓ) <;> simp [hp] at hi; simp [f, hp]
    exact (Finset.card_image_of_injOn hinj).symm.trans_le
      ((Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_fin L)))
  have h1 : n / N + 1 + L ≤ C.card + W.card := (Finset.card_range _).symm.trans_le
    ((Finset.card_le_card hR_sub).trans (Finset.card_union_le C W))
  have hpos_ge := (Nat.mul_le_mul_right N (by omega : n / N + 1 ≤ C.card)).trans
    (hcore_le w (n / N + 1 + L)); omega

private lemma coverMincard_univ_le_block_itinerary {X : Type*} {T : X → X}
    {U₀ V : SetRel X X} [V.IsRefl] [V.IsSymm] (hV4 : (V ○ V) ○ (V ○ V) ⊆ U₀)
    {N : ℕ} (hN : 1 ≤ N) {s₀ : Finset X} (hs₀_ne : s₀.Nonempty)
    {G : Set X} (hG_cov : ∀ y ∈ G, ∃ z ∈ s₀, y ∈ (dynEntourage T (V ○ V) N).ball z)
    {L : ℕ} {B : Fin L → Set X} (hK_cov : ∀ y, y ∉ G → ∃ ℓ : Fin L, y ∈ B ℓ)
    (hB_diam : ∀ ℓ : Fin L, ∀ a ∈ B ℓ, ∀ b ∈ B ℓ, (a, b) ∈ V ○ V)
    (hB_wander : ∀ ℓ : Fin L, ∀ w : X, ∀ k₁ k₂ : ℕ, k₁ < k₂ → T^[k₁] w ∈ B ℓ → T^[k₂] w ∉ B ℓ)
    (n : ℕ) : coverMincard T Set.univ U₀ n ≤
      ((n / N + L + 2) ^ (L + 1) * s₀.card ^ (n / N + 1) : ℕ) := by
  classical
  have : Nonempty s₀ := hs₀_ne.coe_sort; let q : ℕ := n / N + 1
  have hnq : n < q * N := by simpa [q, mul_comm] using Nat.lt_mul_div_succ n hN
  obtain ⟨pos, step, hp0, hnone, hp_none, hp_inl, hp_inr, hmono, hwander, hcore_le, hterm⟩ :=
    exists_itinerary_orbit hN hG_cov hK_cov hB_wander n
  let cc (w : X) (m : ℕ) : ℕ := ((Finset.range m).filter (fun i ↦ isCoreSym (step w i))).card
  have hcc_lt (w : X) (i : ℕ) {z : s₀} (h : step w i = some (Sum.inl z)) : cc w i < q :=
    (Nat.mul_lt_mul_right (by omega : 0 < N)).mp
      ((hcore_le w i).trans_lt (((hp_inl w i h).1).trans hnq))
  let stopIdx (w : X) : Fin (q + L + 1) :=
    if h : ∃ i < q + L, step w i = none then ⟨Nat.find h, Nat.lt_succ_of_lt (Nat.find_spec h).1⟩
    else ⟨q + L, Nat.lt_succ_self _⟩; let wanderIdx (w : X) (ℓ : Fin L) : Option (Fin (q + L)) :=
    if h : ∃ i : Fin (q + L), step w i = some (Sum.inr ℓ) then some (Classical.choose h) else none
  let coreVal (w : X) (i : ℕ) : s₀ :=
    match step w i with | some (Sum.inl z) => z | _ => Classical.arbitrary s₀
  let coreSeq (w : X) (m : Fin q) : s₀ :=
    if h : ∃ i : Fin (q + L), isCoreSym (step w i) ∧ cc w i = m.val then
      coreVal w (Classical.choose h).val else Classical.arbitrary s₀
  let Code := Fin (q + L + 1) × (Fin L → Option (Fin (q + L))) × (Fin q → s₀)
  let code (w : X) : Code := (stopIdx w, wanderIdx w, coreSeq w)
  have hstop_iff (w : X) (i : Fin (q + L)) : step w i = none ↔ (stopIdx w).val ≤ i.val := by
    dsimp only [stopIdx]; by_cases hex : ∃ j < q + L, step w j = none
    · rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact ⟨fun hi ↦ Nat.find_min' hex ⟨i.isLt, hi⟩, fun hle ↦
        (hnone w i).mpr (((hnone w _).mp (Nat.find_spec hex).2).trans (hmono w hle))⟩
    · rw [dite_eq_right_of_eq_false (eq_false hex)]
      exact ⟨fun hi ↦ False.elim (hex ⟨i.val, i.isLt, hi⟩),
        fun hle ↦ absurd (i.isLt.trans_le hle) (lt_irrefl _)⟩
  have hwander_iff (w : X) (ℓ : Fin L) (i : Fin (q + L)) :
      wanderIdx w ℓ = some i ↔ step w i = some (Sum.inr ℓ) := by
    dsimp only [wanderIdx]; by_cases hex : ∃ j : Fin (q + L), step w j = some (Sum.inr ℓ)
    · rw [dite_eq_left_of_eq_true (eq_true hex), Option.some.injEq]
      exact ⟨fun h ↦ h ▸ Classical.choose_spec hex,
        fun hi ↦ Fin.ext (hwander w (Classical.choose_spec hex) hi)⟩
    · rw [dite_eq_right_of_eq_false (eq_false hex)]
      exact ⟨by rintro ⟨⟩, fun hi ↦ False.elim (hex ⟨i, hi⟩)⟩
  have hcoreSeq_eq (w : X) (i : Fin (q + L)) {z : s₀} (hi : step w i = some (Sum.inl z)) :
      coreSeq w ⟨cc w i, hcc_lt w i hi⟩ = z := by
    dsimp only [coreSeq]
    have hex : ∃ j : Fin (q + L), isCoreSym (step w j) ∧ cc w j = cc w i := ⟨i, by simp [hi], rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]; obtain ⟨hjc, hcc⟩ := Classical.choose_spec hex
    have hlt_ne {a b : ℕ} (hab : a < b) (ha : isCoreSym (step w a) = true) : cc w a ≠ cc w b :=
      (Finset.card_lt_card <| (Finset.ssubset_iff_of_subset
        (Finset.filter_subset_filter _ (Finset.range_mono hab.le))).mpr
        ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hab, ha⟩, by simp⟩).ne
    have hj_eq : (Classical.choose hex).val = i.val :=
      (lt_trichotomy (Classical.choose hex).val i.val).elim (fun h ↦ absurd hcc (hlt_ne h hjc))
        (fun h ↦ h.elim id fun h ↦ absurd hcc.symm (hlt_ne h (by simp [hi])))
    simp [coreVal, hj_eq, hi]
  have hclose {w₁ w₂ : X} (hcode : code w₁ = code w₂) : (w₁, w₂) ∈ dynEntourage T U₀ n := by
    have hsame : ∀ m ≤ q + L, pos w₁ m = pos w₂ m ∧ (∀ j < m, step w₁ j = step w₂ j) ∧
        ∀ k < pos w₁ m, (T^[k] w₁, T^[k] w₂) ∈ U₀ := fun m ↦ by
      induction m with
      | zero => exact fun _ ↦ ⟨by rw [hp0, hp0], fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
          fun _ hk ↦ absurd hk (by simp [hp0])⟩
      | succ m ih =>
        intro hm; have hm_lt := Nat.lt_of_succ_le hm; obtain ⟨hp_eq, hs_lt, hU_lt⟩ := ih hm_lt.le
        have hstep_m : step w₁ m = step w₂ m := by
          let idx : Fin (q + L) := ⟨m, hm_lt⟩
          have hstop : stopIdx w₁ = stopIdx w₂ := congrArg Prod.fst hcode
          have hwander_eq : wanderIdx w₁ = wanderIdx w₂ := congrArg (Prod.fst ∘ Prod.snd) hcode
          have hcore_eq : coreSeq w₁ = coreSeq w₂ := congrArg (Prod.snd ∘ Prod.snd) hcode
          have hcc_eq : cc w₁ m = cc w₂ m := by
            dsimp only [cc]; congr 1; exact Finset.filter_congr fun j hj ↦ by
              rw [hs_lt j (Finset.mem_range.mp hj)]
          rcases hp₁ : step w₁ idx with _ | (z₁ | ℓ₁)
          · exact ((hstop_iff w₂ idx).mpr (hstop ▸ (hstop_iff w₁ idx).mp hp₁)).symm
          · rcases hp₂ : step w₂ idx with _ | (z₂ | ℓ₂)
            · exact absurd ((hstop_iff w₁ idx).mpr (hstop.symm ▸ (hstop_iff w₂ idx).mp hp₂))
                (by simp [hp₁])
            · congr 2; exact (hcoreSeq_eq w₁ idx hp₁).symm.trans
                ((congrFun hcore_eq _).trans ((congrArg (coreSeq w₂) (Fin.ext hcc_eq)).trans
                  (hcoreSeq_eq w₂ idx hp₂)))
            · have hw₂ := (hwander_iff w₂ ℓ₂ idx).mpr hp₂
              rw [← hwander_eq, hwander_iff, hp₁] at hw₂; simp at hw₂
          · have hw₁ := (hwander_iff w₁ ℓ₁ idx).mpr hp₁
            rwa [hwander_eq, hwander_iff, eq_comm] at hw₁
        have hs_le (j : ℕ) (hj : j < m + 1) : step w₁ j = step w₂ j :=
          (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hs_lt j) (· ▸ hstep_m)
        rcases hp₁ : step w₁ m with _ | (z | ℓ)
        · rw [hp_none w₁ m hp₁, hp_none w₂ m (hstep_m.symm.trans hp₁)]; exact ⟨hp_eq, hs_le, hU_lt⟩
        · obtain ⟨_, hn₁, hb₁⟩ := hp_inl w₁ m hp₁
          obtain ⟨_, hn₂, hb₂⟩ := hp_inl w₂ m (hstep_m.symm.trans hp₁)
          refine ⟨by rw [hn₁, hn₂, hp_eq], hs_le, fun k hk ↦ ?_⟩
          rcases lt_or_ge k (pos w₁ m) with hlt | hge
          · exact hU_lt k hlt
          · have hj : k - pos w₁ m < N := by omega
            have hw₁ : (T^[k] w₁, T^[k - pos w₁ m] (z : X)) ∈ V ○ V := by
              simpa [← Function.iterate_add_apply, show k - pos w₁ m + pos w₁ m = k by omega] using
                mem_ball_dynEntourage.mp hb₁ (k - pos w₁ m) hj
            have hw₂ : (T^[k] w₂, T^[k - pos w₁ m] (z : X)) ∈ V ○ V := by
              simpa [← Function.iterate_add_apply, show k - pos w₁ m + pos w₂ m = k by omega] using
                mem_ball_dynEntourage.mp hb₂ (k - pos w₁ m) hj
            exact hV4 (SetRel.prodMk_mem_comp hw₁ ((V ○ V).symm hw₂))
        · obtain ⟨_, hn₁, hB₁⟩ := hp_inr w₁ m hp₁
          obtain ⟨_, hn₂, hB₂⟩ := hp_inr w₂ m (hstep_m.symm.trans hp₁)
          refine ⟨by rw [hn₁, hn₂, hp_eq], hs_le, fun k hk ↦ ?_⟩
          rcases lt_or_ge k (pos w₁ m) with hlt | hge
          · exact hU_lt k hlt
          · rw [show k = pos w₁ m by omega]
            exact hV4 (SetRel.prodMk_mem_comp (hB_diam ℓ _ hB₁ _ (by rwa [hp_eq]))
              (SetRel.rfl (V ○ V)))
    exact mem_dynEntourage.mpr fun k hk ↦ (hsame (q + L) le_rfl).2.2 k (hk.trans_le (hterm w₁))
  let rep (c : Code) : X := if hc : ∃ w : X, code w = c then Classical.choose hc else hs₀_ne.choose
  have hcov : IsDynCoverOf T Set.univ U₀ n (Finset.univ.image rep) := fun w _ ↦ by
    have hex : ∃ w' : X, code w' = code w := ⟨w, rfl⟩
    have hrep_code : code (rep (code w)) = code w := by
      dsimp only [rep]; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact Classical.choose_spec hex
    exact ⟨rep (code w), Finset.mem_coe.mpr (Finset.mem_image_of_mem rep (Finset.mem_univ _)),
      hclose hrep_code.symm⟩
  refine hcov.coverMincard_le_card.trans ?_; norm_cast
  calc (Finset.univ.image rep).card ≤ (Finset.univ : Finset Code).card := Finset.card_image_le
    _ = (q + L + 1) * (q + L + 1) ^ L * s₀.card ^ q := by
        simp only [Code, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
          Fintype.card_option, Fintype.card_coe]; ring
    _ = (n / N + L + 2) ^ (L + 1) * s₀.card ^ (n / N + 1) := by
        rw [show q + L + 1 = n / N + L + 2 by dsimp [q]; omega,
          show q = n / N + 1 from rfl, ← pow_succ']

section CompactNonwandering

variable {X : Type*} [UniformSpace X] [CompactSpace X]

/-- **Bowen's Nonwandering Concentration Theorem**: on any compact uniform space $X$, every
continuous self-map $T : X \to X$ has full-space topological entropy equal to its topological
entropy on the nonwandering set $\Omega(T)$ (`Dynamics.nonwanderingSet` $T$). -/
theorem coverEntropy_univ_eq_nonwanderingSet {T : X → X} (hT : Continuous T) :
    coverEntropy T Set.univ = coverEntropy T (nonwanderingSet T) := by
  classical
  rcases isEmpty_or_nonempty X with _ | _
  · rw [Set.eq_empty_of_isEmpty (Set.univ : Set X), Set.eq_empty_of_isEmpty (nonwanderingSet T)]
  refine le_antisymm ?_ (coverEntropy_monotone T (subset_univ _))
  have hNW_ne : (nonwanderingSet T).Nonempty := nonempty_nonwanderingSet hT
  refine ereal_le_of_forall_gt (coverEntropy_nonneg T hNW_ne) fun β hβ ↦ ?_
  refine iSup₂_le fun (U₀ : SetRel X X) (hU₀ : U₀ ∈ 𝓤 X) ↦ ?_
  obtain ⟨W₁ : SetRel X X, hW₁_uni, _, hW₁_sub⟩ := comp_symm_mem_uniformity_sets hU₀
  obtain ⟨W₂ : SetRel X X, hW₂_uni, _, hW₂_sub⟩ := comp_symm_mem_uniformity_sets hW₁_uni
  obtain ⟨V : SetRel X X, ⟨hV_uni, hV_open, hV_symm⟩, hV_W₂⟩ :=
    uniformity_hasBasis_open_symmetric.mem_iff.mp hW₂_uni
  have : V.IsRefl := isRefl_of_mem_uniformity hV_uni; have hV4 : (V ○ V) ○ (V ○ V) ⊆ U₀ :=
    (SetRel.comp_subset_comp (SetRel.comp_subset_comp hV_W₂ hV_W₂)
      (SetRel.comp_subset_comp hV_W₂ hV_W₂)).trans
      ((SetRel.comp_subset_comp hW₂_sub hW₂_sub).trans hW₁_sub)
  obtain ⟨U : SetRel X X, hU_uni, _, hU_V⟩ := comp_symm_mem_uniformity_sets hV_uni
  have : U.IsRefl := isRefl_of_mem_uniformity hU_uni
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <| eventually_le_exp
    ((coverEntropyEntourage_le_coverEntropy T (nonwanderingSet T) hU_uni).trans_lt hβ)
  let N := max N₀ 1; have hN : 1 ≤ N := le_max_right N₀ 1
  have hN_bound : (coverMincard T (nonwanderingSet T) U N).toENNReal ≤
      ENNReal.ofReal (Real.exp (β * (N : ℝ))) := by
    simpa [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe] using hN₀ N (le_max_left N₀ 1)
  obtain ⟨s₀, hs₀_cov, hs₀_card_eq⟩ := (coverMincard_finite_iff T (nonwanderingSet T) U N).mp <| by
    rw [← ENat.toENNReal_lt, ENat.toENNReal_top]; exact hN_bound.trans_lt ENNReal.ofReal_lt_top
  have hs₀_ne : s₀.Nonempty := Finset.coe_nonempty.mp (hs₀_cov.nonempty hNW_ne)
  have hs₀_real : (s₀.card : ℝ) ≤ Real.exp (β * (N : ℝ)) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _), ENNReal.ofReal_natCast,
      show (s₀.card : ℝ≥0∞) = (coverMincard T (nonwanderingSet T) U N).toENNReal by
        rw [← hs₀_card_eq, ENat.toENNReal_coe]]; exact hN_bound
  let G : Set X := ⋃ x ∈ nonwanderingSet T, (dynEntourage T V N).ball x
  have hG_open : IsOpen G := isOpen_biUnion fun x _ ↦
    (isOpen.dynEntourage hT hV_open N).preimage (Continuous.prodMk_left x)
  have hNW_sub_G : nonwanderingSet T ⊆ G := fun x hx ↦
    mem_biUnion hx (SetRel.rfl (dynEntourage T V N))
  have hG_cov : ∀ y ∈ G, ∃ z ∈ s₀, y ∈ (dynEntourage T (V ○ V) N).ball z := fun y hy ↦ by
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp hy; obtain ⟨z, hz, hxz⟩ := hs₀_cov hx
    exact ⟨z, Finset.mem_coe.mp hz, dynEntourage_comp_subset T V V N
      (SetRel.prodMk_mem_comp hxy (dynEntourage_monotone T N
        (SetRel.left_subset_comp.trans hU_V) hxz))⟩
  let K : Set X := Gᶜ; have hK_wander : ∀ y ∈ K, ∃ E : SetRel X X, E ∈ 𝓤 X ∧ IsOpen E ∧ E ⊆ V ∧
      ∀ m ≥ 1, E.ball y ∩ T^[m] ⁻¹' E.ball y = ∅ := fun y hy ↦ by
    have hy_not_nw : ¬ IsNonwanderingPt T y := fun hy_nw ↦
      hy (hNW_sub_G (mem_nonwanderingSet_iff.mpr hy_nw))
    rw [isNonwanderingPt_iff_isOpen] at hy_not_nw; push Not at hy_not_nw
    obtain ⟨W, hWo, hyW, hW_emp⟩ := hy_not_nw
    obtain ⟨E₀ : SetRel X X, hE₀_uni, hE₀_ball⟩ := UniformSpace.mem_nhds_iff.mp (hWo.mem_nhds hyW)
    obtain ⟨E : SetRel X X, ⟨hE_uni, hE_open, _⟩, hE_sub⟩ :=
      uniformity_hasBasis_open_symmetric.mem_iff.mp (Filter.inter_mem hE₀_uni hV_uni)
    refine ⟨E, hE_uni, hE_open, hE_sub.trans inter_subset_right, fun m hm ↦ ?_⟩
    have hsub_W : E.ball y ⊆ W :=
      (SetRel.ball_mono (hE_sub.trans inter_subset_left) y).trans hE₀_ball
    refine Set.eq_empty_iff_forall_notMem.mpr fun a ⟨ha1, ha2⟩ ↦ ?_
    have hmem_W : a ∈ W ∩ T^[m] ⁻¹' W := ⟨hsub_W ha1, hsub_W ha2⟩
    rw [hW_emp m hm] at hmem_W; exact hmem_W
  choose! E hE_uni hE_open hE_V hE_emp using hK_wander
  have hK_sub : K ⊆ ⋃ y ∈ K, (E y).ball y := fun y hy ↦ by
    have : (E y).IsRefl := isRefl_of_mem_uniformity (hE_uni y hy)
    exact mem_biUnion hy (SetRel.rfl (E y))
  obtain ⟨tK, htK_sub, htK_fin, htK_cov⟩ :=
    hG_open.isClosed_compl.isCompact.elim_finite_subcover_image
      (fun y hy ↦ (hE_open y hy).preimage (Continuous.prodMk_left y)) hK_sub
  let eFin : htK_fin.toFinset ≃ Fin htK_fin.toFinset.card := htK_fin.toFinset.equivFin
  let yc (ℓ : Fin htK_fin.toFinset.card) : X := (eFin.symm ℓ).val
  have hy_mem (ℓ : Fin htK_fin.toFinset.card) : yc ℓ ∈ K :=
    htK_sub (htK_fin.mem_toFinset.mp (eFin.symm ℓ).property)
  let B (ℓ : Fin htK_fin.toFinset.card) : Set X := (E (yc ℓ)).ball (yc ℓ)
  have hK_cov_fin : ∀ y, y ∉ G → ∃ ℓ, y ∈ B ℓ := fun y hy ↦ by
    obtain ⟨z, hz_t, hyz⟩ := mem_iUnion₂.mp (htK_cov hy)
    exact ⟨eFin ⟨z, htK_fin.mem_toFinset.mpr hz_t⟩, by
      dsimp only [B, yc]; rw [Equiv.symm_apply_apply]; exact hyz⟩
  have hB_diam : ∀ ℓ, ∀ a ∈ B ℓ, ∀ b ∈ B ℓ, (a, b) ∈ V ○ V := fun ℓ a ha b hb ↦
    SetRel.prodMk_mem_comp (hE_V _ (hy_mem ℓ) ha) (V.symm (hE_V _ (hy_mem ℓ) hb))
  have hB_wander : ∀ ℓ (w : X) (k₁ k₂ : ℕ), k₁ < k₂ → T^[k₁] w ∈ B ℓ → T^[k₂] w ∉ B ℓ := by
    intro ℓ w k₁ k₂ hlt hk₁ hk₂; have hmem : T^[k₁] w ∈ B ℓ ∩ T^[k₂ - k₁] ⁻¹' B ℓ :=
      ⟨hk₁, by simpa [← Function.iterate_add_apply, show k₂ - k₁ + k₁ = k₂ by omega] using hk₂⟩
    rw [hE_emp _ (hy_mem ℓ) (k₂ - k₁) (by omega)] at hmem; exact hmem
  exact (expGrowthSup_monotone fun n ↦ by
      simpa using ENat.toENNReal_mono (coverMincard_univ_le_block_itinerary hV4 hN hs₀_ne hG_cov
        hK_cov_fin hB_diam hB_wander n)).trans
    (expGrowthSup_poly_mul_pow_le hN (Finset.card_pos.mpr hs₀_ne) hs₀_real)

/-- On a compact uniform space, finite $\Omega(T)$ implies $h_{\mathrm{top}}(T, X) \le 0$. -/
theorem coverEntropy_univ_le_zero_of_finite_nonwanderingSet {T : X → X} (hT : Continuous T)
    (hfin : (nonwanderingSet T).Finite) : coverEntropy T Set.univ ≤ 0 := by
  rw [coverEntropy_univ_eq_nonwanderingSet hT]; exact coverEntropy_le_zero_of_finite T hfin

/-- On a nonempty compact uniform space, finite $\Omega(T)$ implies $h_{\mathrm{top}}(T, X) = 0$. -/
theorem coverEntropy_univ_eq_zero_of_finite_nonwanderingSet [Nonempty X] {T : X → X}
    (hT : Continuous T) (hfin : (nonwanderingSet T).Finite) : coverEntropy T Set.univ = 0 := by
  rw [coverEntropy_univ_eq_nonwanderingSet hT]
  exact coverEntropy_of_finite T (nonempty_nonwanderingSet hT) hfin

end CompactNonwandering

end Dynamics
