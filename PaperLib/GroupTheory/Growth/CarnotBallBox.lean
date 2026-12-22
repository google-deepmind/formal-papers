module

public import PaperLib.GroupTheory.Growth.CarnotBall
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.GroupTheory.AsymptoticRigidity.LowerCentralRank
import PaperLib.GroupTheory.Nilpotent.LocallyNilpotent

/-!
# Discrete and Continuous Ball–Box Theorems for Torsion-Free Nilpotent Groups

Using the graded Malcev/Hall coordinate system (`HallGroup G r`), simple commutator power words,
and rescaled convergence to Carnot rays (`CarnotBall`), this module establishes both:

1. **Discrete Ball–Box theorem** (`HallGroup.exists_wordBall_of_malcevBox`):
   if $|x_l(g)| \le B^{w_l}$ for all $l$ ($B \ge 1$), then $g \in B_S(K B)$.
2. **Continuous Carnot Ball–Box theorem** (`HallGroup.exists_carnotBall_of_box`):
   if $|x_l| \le R^{w_l}$ for all $l$ ($R \ge 0$), then $x \in B_C(K R)$.

## References

* P. Pansu, "Croissance des boules et des géodésiques fermées dans les nilvariétés",
  *Ergodic Theory Dynam. Systems* **3** (1983), no. 3, 415–445.
* E. Breuillard and E. Le Donne, "On the rate of convergence to the asymptotic cone for nilpotent
  groups and subFinsler geometry", *Proc. Natl. Acad. Sci. USA* **110** (2013), no. 48,
  19220–19226.
-/

public section

open scoped BigOperators Pointwise commutatorElement

namespace PaperLib.GroupTheory.Growth

section BallBox

variable {G : Type*} [Group G] {r : ℕ} (M : HallGroup G r)

/-! ### Simple Commutator Matching and Power Words -/

open scoped PaperLib.Group

private def simpleComm {H : Type*} [Group H] : ∀ k : ℕ, (Fin (k + 1) → H) → H
  | 0, f => f 0
  | k + 1, f => ⁅f 0, simpleComm k (Fin.tail f)⁆

private lemma simpleComm_mem {H : Type*} [Group H] :
    ∀ (k : ℕ) (f : Fin (k + 1) → H), simpleComm k f ∈ Group.lowerCentralSeriesOne H (k + 1)
  | 0, f => Group.mem_lowerCentralSeriesOne_one (f 0)
  | k + 1, f => Group.comm_mem_lowerCentralSeriesOne_succ (f 0) (simpleComm_mem k (Fin.tail f))

private def simpleCommFactor {H : Type*} [Group H] (k : ℕ) (f : Fin (k + 1) → H) :
    Group.LowerCentralFactor H (k + 1) :=
  QuotientGroup.mk ⟨simpleComm k f, simpleComm_mem k f⟩

private lemma simpleCommFactor_succ {H : Type*} [Group H] (k : ℕ) (f : Fin (k + 2) → H) :
    simpleCommFactor (k + 1) f = Group.lowerCentralPairing H (Nat.succ_pos k)
      (QuotientGroup.mk ⟨f 0, Group.mem_lowerCentralSeriesOne_one (f 0)⟩)
      (simpleCommFactor k (Fin.tail f)) := by
  rw [simpleCommFactor, simpleCommFactor, Group.lowerCentralPairing_mk_mk]; rfl

private lemma simpleCommFactor_pow {H : Type*} [Group H] :
    ∀ (k : ℕ) (f : Fin (k + 1) → H) (e : Fin (k + 1) → ℕ),
      simpleCommFactor k (fun i ↦ f i ^ e i) = (simpleCommFactor k f) ^ (∏ i : Fin (k + 1), e i)
  | 0, f, e => by
    rw [simpleCommFactor, simpleCommFactor, Fin.prod_univ_one, ← QuotientGroup.mk_pow]; congr 1
  | k + 1, f, e => by
    rw [simpleCommFactor_succ, simpleCommFactor_succ, Fin.prod_univ_succ]
    have htail : Fin.tail (fun i : Fin (k + 2) ↦ f i ^ e i) =
        fun j : Fin (k + 1) ↦ (Fin.tail f j) ^ (e j.succ) := funext fun _ ↦ rfl
    rw [htail, simpleCommFactor_pow k (Fin.tail f) (fun j ↦ e j.succ), map_pow]
    have hpow0 : (QuotientGroup.mk ⟨f 0 ^ e 0, Group.mem_lowerCentralSeriesOne_one _⟩ :
        Group.LowerCentralFactor H 1) =
        (QuotientGroup.mk ⟨f 0, Group.mem_lowerCentralSeriesOne_one _⟩) ^ e 0 := by
      rw [← QuotientGroup.mk_pow]; congr 1
    rw [hpow0, map_pow, MonoidHom.pow_apply, ← pow_mul]

private def invHead {H : Type*} [Group H] {k : ℕ} (f : Fin (k + 1) → H) : Fin (k + 1) → H :=
  fun i ↦ if i = 0 then (f 0)⁻¹ else f i

private lemma simpleCommFactor_invHead {H : Type*} [Group H] :
    ∀ (k : ℕ) (f : Fin (k + 1) → H), simpleCommFactor k (invHead f) = (simpleCommFactor k f)⁻¹
  | 0, f => by
    rw [simpleCommFactor, simpleCommFactor, ← QuotientGroup.mk_inv]
    congr 1
  | k + 1, f => by
    rw [simpleCommFactor_succ, simpleCommFactor_succ]
    have htail : Fin.tail (invHead f) = Fin.tail f := by
      funext j; simp [Fin.tail, invHead, Fin.succ_ne_zero]
    have hhead : (QuotientGroup.mk ⟨invHead f 0, Group.mem_lowerCentralSeriesOne_one _⟩ :
        Group.LowerCentralFactor H 1) =
        (QuotientGroup.mk ⟨f 0, Group.mem_lowerCentralSeriesOne_one _⟩)⁻¹ := by
      rw [← QuotientGroup.mk_inv]; congr 1
    rw [htail, hhead, map_inv, MonoidHom.inv_apply]

private lemma inv_mem_symmUnitFinset {H : Type*} [Group H] [DecidableEq H] (S : Finset H)
    {x : H} (hx : x ∈ Group.symmUnitFinset S) : x⁻¹ ∈ Group.symmUnitFinset S := by
  rcases Group.mem_symmUnitFinset_iff.mp hx with h | h | rfl
  · exact Group.mem_symmUnitFinset_iff.mpr (Or.inr (Or.inl (by simpa using h)))
  · exact Group.mem_symmUnitFinset_iff.mpr (Or.inl h)
  · rw [inv_one]; exact Group.one_mem_symmUnitFinset S

private lemma inv_mem_wordBall {H : Type*} [Group H] [DecidableEq H] (S : Finset H) :
    ∀ {n : ℕ} {x : H}, x ∈ Group.wordBall S n → x⁻¹ ∈ Group.wordBall S n
  | 0, x, hx => by
    rw [Group.wordBall_zero, Finset.mem_singleton] at hx
    subst hx; rw [inv_one]; exact Group.one_mem_wordBall S 0
  | n + 1, x, hx => by
    rw [Group.wordBall_add, Group.wordBall_one, Finset.mem_mul] at hx
    obtain ⟨y, hy, s, hs, rfl⟩ := hx
    rw [mul_inv_rev, show n + 1 = 1 + n by omega, Group.wordBall_add, Group.wordBall_one]
    exact Finset.mul_mem_mul (inv_mem_symmUnitFinset S hs) (inv_mem_wordBall S hy)

private lemma mul_mem_wordBall {H : Type*} [Group H] [DecidableEq H] (S : Finset H)
    {m n : ℕ} {x y : H} (hx : x ∈ Group.wordBall S m) (hy : y ∈ Group.wordBall S n) :
    x * y ∈ Group.wordBall S (m + n) := by
  rw [Group.wordBall_add]; exact Finset.mul_mem_mul hx hy

private lemma pow_mem_wordBall {H : Type*} [Group H] [DecidableEq H] (S : Finset H)
    {x : H} (hx : x ∈ Group.symmUnitFinset S) {m n : ℕ} (hmn : m ≤ n) :
    x ^ m ∈ Group.wordBall S n := by
  refine Group.wordBall_mono hmn ?_
  clear hmn
  induction m with
  | zero => rw [pow_zero]; exact Group.one_mem_wordBall S 0
  | succ k ih =>
    rw [pow_succ, Group.wordBall_add, Group.wordBall_one]
    exact Finset.mul_mem_mul ih hx

private lemma list_prod_mem_wordBall {H : Type*} [Group H] [DecidableEq H] (S : Finset H)
    {α : Type*} (g : α → H) (w : α → ℕ) (l : List α)
    (hw : ∀ a ∈ l, g a ∈ Group.wordBall S (w a)) :
    (l.map g).prod ∈ Group.wordBall S (l.map w).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact mul_mem_wordBall S (hw a List.mem_cons_self)
      (ih fun b hb ↦ hw b (List.mem_cons_of_mem a hb))

private def commWord {H : Type*} [Group H] : ∀ k : ℕ, (Fin (k + 1) → H) → List H
  | 0, f => [f 0]
  | k + 1, f =>
    let w := commWord k (Fin.tail f)
    [f 0] ++ w ++ [(f 0)⁻¹] ++ w.reverse.map (·⁻¹)

private lemma commWord_mem {H : Type*} [Group H] [DecidableEq H] (S : Finset H) :
    ∀ (k : ℕ) (f : Fin (k + 1) → H), (∀ i, f i ∈ Group.symmUnitFinset S) →
      ∀ a ∈ commWord k f, a ∈ Group.symmUnitFinset S
  | 0, f, hf, a, ha => by
    simp only [commWord, List.mem_singleton] at ha; subst ha; exact hf 0
  | k + 1, f, hf, a, ha => by
    simp only [commWord, List.mem_append, List.mem_singleton, List.mem_map, List.mem_reverse] at ha
    rcases ha with (((rfl | ha) | rfl) | ⟨b, hb, rfl⟩)
    · exact hf 0
    · exact commWord_mem S k (Fin.tail f) (fun j ↦ hf j.succ) a ha
    · exact inv_mem_symmUnitFinset S (hf 0)
    · exact inv_mem_symmUnitFinset S (commWord_mem S k (Fin.tail f) (fun j ↦ hf j.succ) b hb)

private lemma prod_commWord_pow {H : Type*} [Group H] :
    ∀ (k : ℕ) (f : Fin (k + 1) → H) (n : ℕ),
      ((commWord k f).map fun a ↦ a ^ n).prod = simpleComm k (fun i ↦ f i ^ n)
  | 0, f, n => by simp [commWord, simpleComm]
  | k + 1, f, n => by
    simp only [commWord, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, simpleComm, commutatorElement_def]
    have htail : Fin.tail (fun i : Fin (k + 2) ↦ f i ^ n) =
        fun j : Fin (k + 1) ↦ (Fin.tail f j) ^ n := rfl
    rw [htail, prod_commWord_pow k (Fin.tail f) n, inv_pow]
    have hrev_inv : ∀ (L : List H),
        ((L.reverse.map (·⁻¹)).map fun a ↦ a ^ n).prod = (L.map fun a ↦ a ^ n).prod⁻¹ := by
      intro L
      induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev, ih, inv_pow]
    rw [hrev_inv, prod_commWord_pow k (Fin.tail f) n]

private def commLen : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 + 2 * commLen k

private lemma simpleComm_pow_mem_wordBall {H : Type*} [Group H] [DecidableEq H] (S : Finset H) :
    ∀ (k : ℕ) (f : Fin (k + 1) → H), (∀ i, f i ∈ Group.symmUnitFinset S) →
      ∀ (e : Fin (k + 1) → ℕ) {n : ℕ}, (∀ i, e i ≤ n) →
        simpleComm k (fun i ↦ f i ^ e i) ∈ Group.wordBall S (commLen k * n)
  | 0, f, hf, e, _, he => by
    rw [commLen, one_mul, simpleComm]; exact pow_mem_wordBall S (hf 0) (he 0)
  | k + 1, f, hf, e, n, he => by
    rw [simpleComm, commutatorElement_def, commLen]
    have ha := pow_mem_wordBall S (hf 0) (he 0)
    have hb := simpleComm_pow_mem_wordBall S k (Fin.tail f) (fun j ↦ hf j.succ)
      (fun j ↦ e j.succ) (fun j ↦ he j.succ)
    rw [show (2 + 2 * commLen k) * n = n + commLen k * n + n + commLen k * n by ring]
    exact mul_mem_wordBall S
      (mul_mem_wordBall S (mul_mem_wordBall S ha hb) (inv_mem_wordBall S ha))
      (inv_mem_wordBall S hb)

private lemma base_n_expansion {n : ℕ} (hn : 1 ≤ n) :
    ∀ (k m : ℕ), m < n ^ (k + 1) → ∑ j : Fin (k + 1), ((m / n ^ j.val) % n) * n ^ j.val = m
  | 0, m, hm => by
    rw [Fin.sum_univ_one]; change (m / n ^ 0 % n) * n ^ 0 = m
    rw [pow_zero, Nat.div_one, mul_one]; exact Nat.mod_eq_of_lt (by simpa using hm)
  | k + 1, m, hm => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
    have hq_lt : m / n < n ^ (k + 1) := (Nat.div_lt_iff_lt_mul hn).mpr (by rwa [pow_succ] at hm)
    rw [show ∑ j : Fin (k + 1), (m / n ^ (j.val + 1) % n) * n ^ (j.val + 1) =
        n * ∑ j : Fin (k + 1), ((m / n) / n ^ j.val % n) * n ^ j.val by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Nat.div_div_eq_div_mul, pow_succ']; ring,
      base_n_expansion hn k (m / n) hq_lt, add_comm, Nat.div_add_mod]

private lemma prod_base_exp (k n d : ℕ) (j : Fin (k + 1)) :
    ∏ i : Fin (k + 1), (if i.val < j.val then n else if i.val = j.val then d else 1) =
      d * n ^ j.val := by
  induction k with
  | zero => rw [Fin.eq_zero j]; simp
  | succ m ih =>
    rw [Fin.prod_univ_succ]; refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, Fin.val_succ, Nat.not_lt_zero,
        Nat.succ_ne_zero, Finset.prod_const_one, mul_one, pow_zero]
    · simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte,
        Nat.succ_lt_succ_iff, Nat.succ_inj]; rw [ih j', pow_succ']; ring

private lemma list_prod_finRange {M : Type*} [CommMonoid M] (n : ℕ) (g : Fin n → M) :
    ((List.finRange n).map g).prod = ∏ j : Fin n, g j := by
  rw [← Fin.prod_ofFn]; congr 1; exact List.ext_getElem (by simp) fun i hi _ ↦ by simp

private lemma exists_commPowerWord {H : Type*} [Group H] [DecidableEq H] (S : Finset H)
    (k : ℕ) (f : Fin (k + 1) → H) (hf : ∀ i, f i ∈ Group.symmUnitFinset S) {n m : ℕ}
    (hn : 1 ≤ n) (hm : m < n ^ (k + 1)) :
    ∃ w : ↥(Group.lowerCentralSeriesOne H (k + 1)),
      w.val ∈ Group.wordBall S ((k + 1) * commLen k * n) ∧
      (QuotientGroup.mk w : Group.LowerCentralFactor H (k + 1)) = (simpleCommFactor k f) ^ m := by
  let e : Fin (k + 1) → Fin (k + 1) → ℕ := fun j i ↦
    if i.val < j.val then n else if i.val = j.val then (m / n ^ j.val) % n else 1
  let u : Fin (k + 1) → ↥(Group.lowerCentralSeriesOne H (k + 1)) := fun j ↦
    ⟨simpleComm k (fun i ↦ f i ^ e j i), simpleComm_mem k _⟩
  let w : ↥(Group.lowerCentralSeriesOne H (k + 1)) := ((List.finRange (k + 1)).map u).prod
  refine ⟨w, ?_, ?_⟩
  · have h1 := list_prod_mem_wordBall S (fun j ↦ (u j).val) (fun _ ↦ commLen k * n)
      (List.finRange (k + 1)) fun j _ ↦ simpleComm_pow_mem_wordBall S k f hf (e j) fun i ↦ by
        dsimp only [e]; split_ifs <;> [exact le_rfl; exact (Nat.mod_lt _ hn).le; exact hn]
    have hcoe : w.val = ((List.finRange (k + 1)).map fun j ↦ (u j).val).prod := by
      change (Group.lowerCentralSeriesOne H (k + 1)).subtype w = _
      dsimp only [w]; rw [map_list_prod, List.map_map]; rfl
    rw [hcoe]; simpa [List.map_const', mul_assoc] using h1
  · let π := QuotientGroup.mk'
      ((Group.lowerCentralSeriesOne H (k + 2)).subgroupOf (Group.lowerCentralSeriesOne H (k + 1)))
    change π ((List.finRange (k + 1)).map u).prod = (simpleCommFactor k f) ^ m
    rw [map_list_prod, List.map_map, list_prod_finRange]
    have hterm (j : Fin (k + 1)) :
        (π ∘ u) j = (simpleCommFactor k f) ^ (((m / n ^ j.val) % n) * n ^ j.val) := by
      change simpleCommFactor k (fun i ↦ f i ^ e j i) = _; rw [simpleCommFactor_pow, prod_base_exp]
    simp_rw [hterm, Finset.prod_pow_eq_pow_sum, base_n_expansion hn k m hm]

private lemma closure_range_simpleCommFactor {H : Type*} [Group H] {T : Set H}
    (hT : Subgroup.closure T = ⊤) :
    ∀ k : ℕ, Subgroup.closure
      (Set.range fun f : Fin (k + 1) → T ↦ simpleCommFactor k (fun i ↦ (f i).val)) = ⊤
  | 0 => by
    let φ : H →* Group.LowerCentralFactor H 1 := (QuotientGroup.mk' _).comp
      { toFun := fun g ↦ ⟨g, Group.mem_lowerCentralSeriesOne_one g⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    have himg : φ '' T = Set.range fun f : Fin 1 → T ↦ simpleCommFactor 0 (fun i ↦ (f i).val) :=
      Set.ext fun _ ↦
        ⟨fun ⟨t, ht, h⟩ ↦ ⟨fun _ ↦ ⟨t, ht⟩, h⟩, fun ⟨f, h⟩ ↦ ⟨(f 0).val, (f 0).property, h⟩⟩
    rw [← himg, ← MonoidHom.map_closure, hT, Subgroup.map_top_of_surjective φ
      fun q ↦ QuotientGroup.induction_on q fun ⟨g, _⟩ ↦ ⟨g, rfl⟩]
  | k + 1 => by
    let K := Subgroup.closure
      (Set.range fun f : Fin (k + 2) → T ↦ simpleCommFactor (k + 1) (fun i ↦ (f i).val))
    refine top_unique ?_
    rw [← Group.closure_range_lowerCentralPairing (Nat.succ_pos k), Subgroup.closure_le]
    rintro _ ⟨u, v, rfl⟩; let B := Group.lowerCentralPairing H (Nat.succ_pos k)
    have hv_fixed :
        ∀ t : T, B (QuotientGroup.mk ⟨t.val, Group.mem_lowerCentralSeriesOne_one t.val⟩) v ∈ K :=
      fun t ↦ (show (⊤ : Subgroup (Group.LowerCentralFactor H (k + 1))) ≤
          K.comap (B (QuotientGroup.mk ⟨t.val, Group.mem_lowerCentralSeriesOne_one t.val⟩)) by
        rw [← closure_range_simpleCommFactor hT k, Subgroup.closure_le]
        rintro _ ⟨g, rfl⟩; refine Subgroup.subset_closure ⟨Fin.cons (α := fun _ ↦ T) t g, ?_⟩
        dsimp only; rw [simpleCommFactor_succ]
        rw [show Fin.tail (fun i : Fin (k + 2) ↦ (Fin.cons (α := fun _ ↦ T) t g i).val) =
          fun j : Fin (k + 1) ↦ (g j).val from funext fun j ↦ by simp [Fin.tail]]; rfl) trivial
    exact (show (⊤ : Subgroup (Group.LowerCentralFactor H 1)) ≤ K.comap ((MonoidHom.eval v).comp B)
      by rw [← closure_range_simpleCommFactor hT 0, Subgroup.closure_le]
         rintro _ ⟨f, rfl⟩; exact hv_fixed (f 0)) trivial

private lemma exists_list_simpleCommFactor_eq {H : Type*} [Group H] [DecidableEq H]
    {S : Finset H} (hS : Subgroup.closure (S : Set H) = ⊤) (k : ℕ)
    (q : Group.LowerCentralFactor H (k + 1)) :
    ∃ L : List (Fin (k + 1) → H), (∀ f ∈ L, ∀ i, f i ∈ Group.symmUnitFinset S) ∧
      (L.map (simpleCommFactor k)).prod = q := by
  let T : Set H := (Group.symmUnitFinset S : Set H)
  have hT_cl : Subgroup.closure T = ⊤ := by
    refine top_unique ?_
    rw [← hS, Subgroup.closure_le]
    intro x hx
    exact Subgroup.subset_closure (Group.subset_symmUnitFinset S hx)
  have hmem : q ∈ Subgroup.closure
      (Set.range fun f : Fin (k + 1) → T ↦ simpleCommFactor k (fun i ↦ (f i).val)) := by
    rw [closure_range_simpleCommFactor hT_cl k]; exact Subgroup.mem_top q
  refine Subgroup.closure_induction
    (p := fun x _ ↦ ∃ L : List (Fin (k + 1) → H), (∀ f ∈ L, ∀ i, f i ∈ Group.symmUnitFinset S) ∧
      (L.map (simpleCommFactor k)).prod = x) ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨f, rfl⟩
    exact ⟨[fun i ↦ (f i).val], fun g hg i ↦ by
      simp only [List.mem_singleton] at hg; subst hg; exact (f i).property, by simp⟩
  · exact ⟨[], by simp, by simp⟩
  · rintro x y _ _ ⟨L₁, hL₁, rfl⟩ ⟨L₂, hL₂, rfl⟩
    exact ⟨L₁ ++ L₂, fun f hf ↦ (List.mem_append.mp hf).elim (hL₁ f) (hL₂ f),
      by simp [List.map_append]⟩
  · rintro x _ ⟨L, hL, rfl⟩
    refine ⟨L.reverse.map invHead, fun g hg i ↦ ?_, ?_⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
      have hf' := hL f (List.mem_reverse.mp hf)
      dsimp only [invHead]; split_ifs
      · exact inv_mem_symmUnitFinset S (hf' 0)
      · exact hf' i
    · have hrev : ∀ (M_list : List (Fin (k + 1) → H)),
          ((M_list.reverse.map invHead).map (simpleCommFactor k)).prod =
            (M_list.map (simpleCommFactor k)).prod⁻¹ := by
        intro M_list
        induction M_list with
        | nil => simp
        | cons f fs ih =>
          simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
            List.prod_append, List.prod_cons, List.prod_nil, one_mul, mul_inv_rev,
            simpleCommFactor_invHead, ih, mul_comm]
      exact hrev L

private lemma HallGroup.exists_comm_match_gen_pow [Group.IsNilpotent G] [DecidableEq G]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) (i : Fin M.sys.dim) :
    ∃ (q : ℕ) (L : List (Fin (M.sys.wt i - 1 + 1) → G)),
      1 ≤ q ∧ (∀ f ∈ L, ∀ t, f t ∈ Group.symmUnitFinset S) ∧
      ∃ hq : (M.sys.gen i) ^ q ∈ Group.lowerCentralSeriesOne G (M.sys.wt i - 1 + 1),
        (L.map (simpleCommFactor (M.sys.wt i - 1))).prod =
          (QuotientGroup.mk ⟨(M.sys.gen i) ^ q, hq⟩ :
            Group.LowerCentralFactor G (M.sys.wt i - 1 + 1)) := by
  have hwt_eq : M.sys.wt i - 1 + 1 = M.sys.wt i := Nat.sub_add_cancel (M.sys.wt_pos i)
  obtain ⟨q, hq_pos, hq_mem⟩ :=
    Subgroup.mem_isolator_iff_exists_pow_mem.mp (M.sys.gen_mem_isolator i)
  have hq_mem' : (M.sys.gen i) ^ q ∈ Group.lowerCentralSeriesOne G (M.sys.wt i - 1 + 1) := by
    rwa [hwt_eq]
  obtain ⟨L, hL_mem, hL_eq⟩ := exists_list_simpleCommFactor_eq hS (M.sys.wt i - 1)
    (QuotientGroup.mk ⟨(M.sys.gen i) ^ q, hq_mem'⟩)
  exact ⟨q, L, hq_pos, hL_mem, hq_mem', hL_eq⟩

/-! ### Discrete Ball–Box Theorem -/

/-- **Discrete Ball–Box Theorem**: if `g ∈ G` satisfies `|M.coordReal g l| ≤ B ^ wt l` for all `l`
(with `1 ≤ B`), then `g ∈ Group.wordBall S (K * B)`. -/
theorem HallGroup.exists_wordBall_of_malcevBox [Group.IsNilpotent G] [DecidableEq G]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (B : ℕ) (g : G), 1 ≤ B →
      (∀ l : Fin M.sys.dim, |M.coordReal g l| ≤ (B : ℝ) ^ M.sys.wt l) →
      g ∈ Group.wordBall S (K * B) := by
  obtain ⟨A_wb, hA_wb1, hA_wb⟩ := M.wordBall_coord_bound S
  obtain ⟨C_mul, hC_mul1, hC_mul⟩ := M.mulReal_box_bound
  have hgen_len : ∀ i : Fin M.sys.dim, ∃ d : ℕ, M.sys.gen i ∈ Group.wordBall S d := fun i ↦ by
    have hmem : M.sys.gen i ∈ Subgroup.closure (S : Set G) := hS ▸ Subgroup.mem_top _
    exact ⟨Group.wordLength (S : Set G) (M.sys.gen i),
      Group.mem_wordBall_iff.mpr ⟨hmem, le_rfl⟩⟩
  choose genLen hgenLen using hgen_len
  have hpeel : ∀ m : ℕ, m ≤ M.sys.dim →
      ∃ (K_m : ℕ) (A_m : ℝ), 1 ≤ K_m ∧ 1 ≤ A_m ∧
        ∀ (B : ℕ) (g : G), 1 ≤ B →
          (∀ l : Fin M.sys.dim, |M.coordReal g l| ≤ (B : ℝ) ^ M.sys.wt l) →
          ∃ u : G, u ∈ Group.wordBall S (K_m * B) ∧
            (∀ j : Fin M.sys.dim, j.val < m → M.coordReal (u * g) j = 0) ∧
            (∀ l : Fin M.sys.dim, |M.coordReal (u * g) l| ≤ (A_m * (B : ℝ)) ^ M.sys.wt l) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, 1, le_rfl, le_rfl, fun B g _ hg ↦ ⟨1, Group.one_mem_wordBall S (1 * B),
        fun j hj ↦ (Nat.not_lt_zero _ hj).elim, fun l ↦ by simpa using hg l⟩⟩
    | succ m ih =>
      intro hm
      obtain ⟨K₀, A₀, hK₀1, hA₀1, hih⟩ := ih (Nat.le_of_succ_le hm)
      let i : Fin M.sys.dim := ⟨m, hm⟩
      let w : ℕ := M.sys.wt i
      let k : ℕ := w - 1
      have hwk : k + 1 = w := Nat.sub_add_cancel (M.sys.wt_pos i)
      have hw_ne : w ≠ 0 := by have := M.sys.wt_pos i; omega
      obtain ⟨q, L, hq1, hL_mem, hq_mem, hL_eq⟩ := M.exists_comm_match_gen_pow hS i
      let c_N : ℕ := Nat.ceil A₀ + 2
      let K_step : ℕ := q * genLen i + L.length * w * commLen k * c_N + 1
      let K₁ : ℕ := K_step + K₀
      let R_step : ℝ := max (A_wb * (K_step : ℝ)) A₀
      let A₁ : ℝ := C_mul * R_step
      have hK₁1 : 1 ≤ K₁ := by omega
      have hR_ge1 : 1 ≤ R_step := le_trans hA₀1 (le_max_right _ _)
      have hA₁1 : 1 ≤ A₁ := by dsimp only [A₁]; nlinarith
      refine ⟨K₁, A₁, hK₁1, hA₁1, fun B g hB hg ↦ ?_⟩
      obtain ⟨u, hu_wb, hu_zero, hu_bd⟩ := hih B g hB hg
      set y := u * g
      let val : ℤ := M.sys.evalProd.symm y i
      let quo : ℤ := val / (q : ℤ)
      let rem : ℤ := val % (q : ℤ)
      have hq_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq1
      have hdiv : (q : ℤ) * quo + rem = val := Int.mul_ediv_add_emod val (q : ℤ)
      have hrem_nn : 0 ≤ rem := Int.emod_nonneg val hq_pos.ne'
      have hrem_lt : rem < (q : ℤ) := Int.emod_lt_of_pos val hq_pos
      let N : ℕ := c_N * B
      have hN1 : 1 ≤ N := Nat.mul_pos (by dsimp only [c_N]; omega) hB
      have hquo_nat_lt : quo.natAbs < N ^ (k + 1) := by
        rw [hwk]
        have hval_r : |(val : ℝ)| ≤ (A₀ * (B : ℝ)) ^ w := hu_bd i
        have hquo_le_val : (quo.natAbs : ℝ) ≤ |(val : ℝ)| := by
          have h1 : |quo| ≤ |val| := by
            have hq1z : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq1
            have h2 : |val| = |(q : ℤ) * quo + rem| := by rw [hdiv]
            by_cases hqn : 0 ≤ quo
            · rw [abs_of_nonneg hqn, h2, abs_of_nonneg (by nlinarith)]
              nlinarith
            · push Not at hqn
              have hle : quo ≤ -1 := by omega
              have hneg : (q : ℤ) * quo + rem ≤ -1 := by nlinarith
              rw [abs_of_neg hqn, h2, abs_of_neg (by linarith)]
              nlinarith
          have h1r : (|quo| : ℝ) ≤ (|val| : ℝ) := by exact_mod_cast h1
          simpa [Int.cast_abs] using h1r
        have hA_lt_cN : A₀ < (c_N : ℝ) := by
          have := Nat.le_ceil A₀
          dsimp only [c_N]; push_cast; linarith
        have hstrict : (A₀ * (B : ℝ)) ^ w < (N : ℝ) ^ w := by
          have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
          have hAB_lt : A₀ * (B : ℝ) < (N : ℝ) := by dsimp only [N]; push_cast; nlinarith
          exact pow_lt_pow_left₀ hAB_lt (by positivity) hw_ne
        have hlt_r : (quo.natAbs : ℝ) < ((N ^ w : ℕ) : ℝ) := by
          push_cast; exact (hquo_le_val.trans hval_r).trans_lt hstrict
        exact_mod_cast hlt_r
      let L_sgn : List (Fin (k + 1) → G) := if 0 ≤ quo then L.map invHead else L
      have hLsgn_len : L_sgn.length = L.length := by dsimp only [L_sgn]; split_ifs <;> simp
      have hLsgn_mem : ∀ f ∈ L_sgn, ∀ t, f t ∈ Group.symmUnitFinset S := by
        intro f hf t
        dsimp only [L_sgn] at hf
        split_ifs at hf
        · obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
          dsimp only [invHead]; split_ifs
          · exact inv_mem_symmUnitFinset S (hL_mem f₀ hf₀ 0)
          · exact hL_mem f₀ hf₀ t
        · exact hL_mem f hf t
      have hex_prod : ∀ (M_list : List (Fin (k + 1) → G)),
          (∀ f ∈ M_list, ∀ t, f t ∈ Group.symmUnitFinset S) →
          ∃ v : ↥(Group.lowerCentralSeriesOne G (k + 1)),
            v.val ∈ Group.wordBall S (M_list.length * (w * commLen k * N)) ∧
            (QuotientGroup.mk v : Group.LowerCentralFactor G (k + 1)) =
              ((M_list.map (simpleCommFactor k)).prod) ^ quo.natAbs := by
        intro M_list
        induction M_list with
        | nil =>
          intro _
          exact ⟨1, by simp, by rw [List.map_nil, List.prod_nil, one_pow]; rfl⟩
        | cons f fs ihfs =>
          intro hM
          obtain ⟨wf, hwf_wb, hwf_mk⟩ :=
            exists_commPowerWord S k f (hM f List.mem_cons_self) hN1 hquo_nat_lt
          obtain ⟨vs, hvs_wb, hvs_mk⟩ := ihfs (fun g hg ↦ hM g (List.mem_cons_of_mem f hg))
          refine ⟨wf * vs, ?_, ?_⟩
          · rw [List.length_cons, Nat.add_mul, one_mul, add_comm]
            exact mul_mem_wordBall S (hwk ▸ hwf_wb) hvs_wb
          · rw [QuotientGroup.mk_mul, hwf_mk, hvs_mk, List.map_cons, List.prod_cons, mul_pow]
      obtain ⟨v, hv_wb, hv_mk⟩ := hex_prod L_sgn hLsgn_mem
      have hv_eq_gen :
          (QuotientGroup.mk v : Group.LowerCentralFactor G (k + 1)) =
            (QuotientGroup.mk ⟨(M.sys.gen i) ^ q, hq_mem⟩ :
              Group.LowerCentralFactor G (k + 1)) ^ (-quo) := by
        rw [hv_mk]
        have hprod_sgn : (L_sgn.map (simpleCommFactor k)).prod =
            if 0 ≤ quo then ((L.map (simpleCommFactor k)).prod)⁻¹
            else (L.map (simpleCommFactor k)).prod := by
          dsimp only [L_sgn]
          split_ifs
          · rw [List.map_map]
            have hinv : ∀ (M_list : List (Fin (k + 1) → G)),
                (M_list.map (simpleCommFactor k ∘ invHead)).prod =
                  (M_list.map (simpleCommFactor k)).prod⁻¹ := by
              intro M_list
              induction M_list with
              | nil => simp
              | cons a as ihas =>
                simp only [List.map_cons, List.prod_cons, Function.comp_apply,
                  simpleCommFactor_invHead, ihas, mul_inv_rev, mul_comm]
            exact hinv L
          · rfl
        rw [hprod_sgn, hL_eq]
        split_ifs with hqn
        · rw [← zpow_natCast, inv_zpow, ← zpow_neg]; congr 1; omega
        · rw [← zpow_natCast]; congr 1; omega
      have hpow_mem : (M.sys.gen i) ^ (-(q : ℤ) * quo) ∈
          Group.lowerCentralSeriesOne G (k + 1) := by
        have : (M.sys.gen i) ^ (-(q : ℤ) * quo) = ((M.sys.gen i) ^ q) ^ (-quo) := by
          rw [← zpow_natCast, ← zpow_mul]; ring_nf
        rw [this]; exact zpow_mem hq_mem (-quo)
      have hpow_zpow : (QuotientGroup.mk ⟨(M.sys.gen i) ^ (-(q : ℤ) * quo), hpow_mem⟩ :
          Group.LowerCentralFactor G (k + 1)) =
          (QuotientGroup.mk ⟨(M.sys.gen i) ^ q, hq_mem⟩) ^ (-quo) := by
        rw [← QuotientGroup.mk_zpow]; congr 1; ext
        change (M.sys.gen i) ^ (-(q : ℤ) * quo) = ((M.sys.gen i) ^ q) ^ (-quo)
        rw [← zpow_natCast, ← zpow_mul]; ring_nf
      have hv_z : ∃ z ∈ Group.lowerCentralSeriesOne G (w + 1),
          v.val = (M.sys.gen i) ^ (-(q : ℤ) * quo) * z := by
        have hmk_eq : (QuotientGroup.mk ⟨(M.sys.gen i) ^ (-(q : ℤ) * quo), hpow_mem⟩ :
            Group.LowerCentralFactor G (k + 1)) = QuotientGroup.mk v :=
          hpow_zpow.trans hv_eq_gen.symm
        rw [QuotientGroup.eq] at hmk_eq
        have hmem_w1 : (((M.sys.gen i) ^ (-(q : ℤ) * quo))⁻¹ * v.val) ∈
            Group.lowerCentralSeriesOne G (w + 1) := by
          rw [← hwk]; exact hmk_eq
        exact ⟨_, hmem_w1, by group⟩
      obtain ⟨z, hz_mem, hv_eq⟩ := hv_z
      let d : G := (M.sys.gen i) ^ (-rem) * v.val
      have hd_eq : d = (M.sys.gen i) ^ (-val) * z := by
        dsimp only [d]; rw [hv_eq, ← mul_assoc, ← zpow_add]; congr 2; linarith
      have hd_wb : d ∈ Group.wordBall S (K_step * B) := by
        have hrem_wb : (M.sys.gen i) ^ (-rem) ∈ Group.wordBall S (q * genLen i) := by
          have hrem_nat : rem.toNat < q := by omega
          have heq_rem : (M.sys.gen i) ^ (-rem) = ((M.sys.gen i)⁻¹) ^ rem.toNat := by
            rw [inv_pow, ← zpow_natCast, ← zpow_neg]; congr 1; omega
          rw [heq_rem]
          have hpow : ∀ t : ℕ, ((M.sys.gen i)⁻¹) ^ t ∈ Group.wordBall S (t * genLen i) := by
            intro t
            induction t with
            | zero => simp
            | succ t iht =>
              rw [pow_succ, Nat.succ_mul]
              exact mul_mem_wordBall S iht (inv_mem_wordBall S (hgenLen i))
          exact Group.wordBall_mono (Nat.mul_le_mul_right (genLen i) hrem_nat.le) (hpow rem.toNat)
        have hsum_le : q * genLen i + L_sgn.length * (w * commLen k * N) ≤ K_step * B := by
          rw [hLsgn_len]; dsimp only [K_step, N]
          have h1 : q * genLen i ≤ (q * genLen i) * B := Nat.le_mul_of_pos_right _ hB
          nlinarith
        exact Group.wordBall_mono hsum_le (mul_mem_wordBall S hrem_wb hv_wb)
      have hd_coord (j : Fin M.sys.dim) (hj : j.val ≤ m) :
          M.coordReal d j = if j = i then -(val : ℝ) else 0 := by
        have hwt_j : M.sys.wt j ≤ w := M.sys.wt_mono (show j ≤ i from hj)
        rw [hd_eq, M.coordReal_mul_isolator_eq w ((M.sys.gen i) ^ (-val)) z
          ((Group.lowerCentralSeriesOne G (w + 1)).le_isolator hz_mem) j hwt_j]
        dsimp only [HallGroup.coordReal_def]
        rw [M.sys.evalProd_symm_gen_zpow i (-val)]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      refine ⟨d * u, ?_, ?_, ?_⟩
      · rw [show K₁ * B = K_step * B + K₀ * B by dsimp only [K₁]; ring]
        exact mul_mem_wordBall S hd_wb hu_wb
      · intro j hj
        have hja : ∀ a : Fin M.sys.dim, a.val < i.val → M.coordReal d a = 0 := fun a ha ↦ by
          have ham : a.val ≤ m := by dsimp only [i] at ha; omega
          rw [hd_coord a ham]
          simp only [Fin.ne_of_lt ha, ↓reduceIte]
        rw [mul_assoc, M.coordReal_mul, M.mulReal_eq_add_of_left_zero i _ _ hja j
          (by dsimp only [i]; omega)]
        by_cases hjm : j.val < m
        · have hjne : j ≠ i := fun h ↦ by subst h; dsimp only [i] at hjm; omega
          rw [hd_coord j (by omega)]
          simp only [hjne, ↓reduceIte, zero_add]
          exact hu_zero j hjm
        · have hji : j = i := Fin.ext (by dsimp only [i]; omega)
          subst hji
          rw [hd_coord i (by dsimp only [i]; omega)]
          simp only [↓reduceIte]
          dsimp only [HallGroup.coordReal_def, val]; ring
      · intro l
        have hRB1 : 1 ≤ R_step * (B : ℝ) := by
          have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
          nlinarith
        have hd_box (j : Fin M.sys.dim) : |M.coordReal d j| ≤ (R_step * (B : ℝ)) ^ M.sys.wt j := by
          have h1 := hA_wb (K_step * B) d hd_wb j
          have hle : A_wb * ((K_step * B : ℕ) : ℝ) ≤ R_step * (B : ℝ) := by
            push_cast; rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg B)
          exact h1.trans (pow_le_pow_left₀ (by positivity) hle _)
        have hy_box (j : Fin M.sys.dim) : |M.coordReal y j| ≤ (R_step * (B : ℝ)) ^ M.sys.wt j :=
          (hu_bd j).trans (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg B)) _)
        rw [mul_assoc, M.coordReal_mul]
        have hmul := hC_mul (R_step * (B : ℝ)) hRB1 (M.coordReal d) (M.coordReal y) hd_box hy_box l
        have hwl_ne : M.sys.wt l ≠ 0 := by have := M.sys.wt_pos l; omega
        have hC_le : C_mul ≤ C_mul ^ M.sys.wt l := le_self_pow₀ hC_mul1 hwl_ne
        calc |M.mulReal (M.coordReal d) (M.coordReal y) l|
            ≤ C_mul * (R_step * (B : ℝ)) ^ M.sys.wt l := hmul
          _ ≤ C_mul ^ M.sys.wt l * (R_step * (B : ℝ)) ^ M.sys.wt l :=
              mul_le_mul_of_nonneg_right hC_le (pow_nonneg (by positivity) _)
          _ = (A₁ * (B : ℝ)) ^ M.sys.wt l := by
              rw [← mul_pow]; congr 1; dsimp only [A₁]; ring
  obtain ⟨K, _, hK1, _, hK⟩ := hpeel M.sys.dim le_rfl
  refine ⟨K, hK1, fun B g hB hg ↦ ?_⟩
  obtain ⟨u, hu_wb, hu_zero, _⟩ := hK B g hB hg
  have hug1 : u * g = 1 := by
    apply M.sys.evalProd.symm.injective
    funext j
    have h0 : (M.sys.evalProd.symm (u * g) j : ℝ) = 0 := hu_zero j j.isLt
    have h0z : M.sys.evalProd.symm (u * g) j = 0 := by exact_mod_cast h0
    have h1z : M.sys.evalProd.symm 1 j = 0 := by
      have h1r : (M.sys.evalProd.symm 1 j : ℝ) = 0 := congrFun M.coordReal_one j
      exact_mod_cast h1r
    rw [h0z, h1z]
  have hg_eq : g = u⁻¹ := eq_inv_of_mul_eq_one_right hug1
  rw [hg_eq]
  exact inv_mem_wordBall S hu_wb

/-! ### Continuous Carnot Ball–Box Theorem -/

/-- **Continuous Carnot Ball–Box Theorem**: given `s : Fin k → G` covering `Group.symmUnitFinset S`
for a finite generating set `S` of `G`, there exists `K ≥ 1` such that every `x : Fin M.sys.dim → ℝ`
with `|x l| ≤ R ^ wt l` (`0 ≤ R`) lies in `M.carnotBall s (K * R)`. -/
theorem HallGroup.exists_carnotBall_of_box [Group.IsNilpotent G] [DecidableEq G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) {k : ℕ} (s : Fin k → G)
    (hs_cov : ∀ a ∈ Group.symmUnitFinset S, ∃ idx : Fin k, s idx = a) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (R : ℝ) (x : Fin M.sys.dim → ℝ), 0 ≤ R →
      (∀ l : Fin M.sys.dim, |x l| ≤ R ^ M.sys.wt l) → x ∈ M.carnotBall s (K * R) := by
  obtain ⟨C_mul, hC_mul1, hC_mul⟩ := M.carnotMul_box_bound
  choose covIdx hcovIdx using hs_cov
  have hlist_mem_ball : ∀ (W : List G), (∀ a ∈ W, a ∈ Group.symmUnitFinset S) →
      M.carnotListProd (W.map fun a ↦ M.carnotRay a 1) ∈ M.carnotBall s (W.length : ℝ) := by
    intro W hW
    induction W with
    | nil =>
      simp only [List.map_nil, HallGroup.carnotListProd_nil, List.length_nil, Nat.cast_zero]
      exact M.zero_mem_carnotBall s le_rfl
    | cons a rest ih =>
      have ha : a ∈ Group.symmUnitFinset S := hW a List.mem_cons_self
      have hrest := ih fun b hb ↦ hW b (List.mem_cons_of_mem a hb)
      have ha_ball : M.carnotRay a 1 ∈ M.carnotBall s 1 := by
        refine ⟨[(covIdx a ha, 1)], by simp, by simp [contCost_def], ?_⟩
        simp [hcovIdx a ha, M.carnotMul_zero]
      simp only [List.map_cons, HallGroup.carnotListProd_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one]
      rw [add_comm]
      exact M.carnotBall_mul_subset s ha_ball hrest
  have hbasis_ray : ∀ i : Fin M.sys.dim, ∃ (q : ℕ) (R_i : ℝ) (c_pos c_neg : Fin M.sys.dim → ℝ),
      1 ≤ q ∧ 0 ≤ R_i ∧ c_neg = M.carnotInv c_pos ∧
      c_pos ∈ M.carnotBall s R_i ∧ c_neg ∈ M.carnotBall s R_i ∧
      (∀ j : Fin M.sys.dim, j.val ≤ i.val →
        c_pos j = if j = i then (q : ℝ) else 0) ∧
      (∀ j : Fin M.sys.dim, j.val ≤ i.val →
        c_neg j = if j = i then -(q : ℝ) else 0) := by
    intro i
    let w : ℕ := M.sys.wt i
    let k' : ℕ := w - 1
    have hwk : k' + 1 = w := Nat.sub_add_cancel (M.sys.wt_pos i)
    obtain ⟨q, L, hq1, hL_mem, hq_mem, hL_eq⟩ := M.exists_comm_match_gen_pow hS i
    let W_pos : List G := L.flatMap (commWord k')
    have hWpos_mem : ∀ a ∈ W_pos, a ∈ Group.symmUnitFinset S := by
      intro a ha
      obtain ⟨f, hf, haf⟩ := List.mem_flatMap.mp ha
      exact commWord_mem S k' f (hL_mem f hf) a haf
    let W_neg : List G := W_pos.reverse.map (·⁻¹)
    have hWneg_mem : ∀ a ∈ W_neg, a ∈ Group.symmUnitFinset S := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact inv_mem_symmUnitFinset S (hWpos_mem b (List.mem_reverse.mp hb))
    let c_pos : Fin M.sys.dim → ℝ := M.carnotListProd (W_pos.map fun a ↦ M.carnotRay a 1)
    let c_neg : Fin M.sys.dim → ℝ := M.carnotInv c_pos
    have hc_neg_eq : c_neg = M.carnotListProd (W_neg.map fun a ↦ M.carnotRay a 1) := by
      dsimp only [c_neg, c_pos, W_neg]
      rw [M.carnotInv_carnotListProd, List.map_map, ← List.map_reverse, List.map_map]
      congr 1
      refine List.map_congr_left fun a _ ↦ ?_
      simp [M.carnotRay_inv, M.carnotRay_neg]
    have hc_pos_ball : c_pos ∈ M.carnotBall s (W_pos.length : ℝ) := hlist_mem_ball W_pos hWpos_mem
    have hc_neg_ball : c_neg ∈ M.carnotBall s (W_pos.length : ℝ) := by
      rw [hc_neg_eq]
      have hlen : W_neg.length = W_pos.length := by simp [W_neg]
      rw [← hlen]
      exact hlist_mem_ball W_neg hWneg_mem
    have hc_pos_coord : ∀ j : Fin M.sys.dim, j.val ≤ i.val →
        c_pos j = if j = i then (q : ℝ) else 0 := by
      intro j hj
      have hwt_j : M.sys.wt j ≤ w := M.sys.wt_mono (show j ≤ i from hj)
      have hlim := (tendsto_pi_nhds.mp (M.dilate_list_pow_tendsto_carnotListProd W_pos)) j
      have hconst : ∀ᶠ n : ℕ in Filter.atTop,
          M.dilate (1 / (n : ℝ)) (M.coordReal ((W_pos.map fun a ↦ a ^ n).prod)) j =
            if j = i then (q : ℝ) else 0 := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hprod_eq : (W_pos.map fun a ↦ a ^ n).prod =
            (L.map fun f ↦ simpleComm k' (fun t ↦ f t ^ n)).prod := by
          have hflat : ∀ (M_list : List (Fin (k' + 1) → G)),
              ((M_list.flatMap (commWord k')).map fun a ↦ a ^ n).prod =
                (M_list.map fun f ↦ simpleComm k' (fun t ↦ f t ^ n)).prod := by
            intro M_list
            induction M_list with
            | nil => simp
            | cons f fs ihfs =>
              simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
                List.prod_cons, prod_commWord_pow, ihfs]
          exact hflat L
        have hmem_list : ∀ (M_list : List (Fin (k' + 1) → G)),
            (M_list.map fun f ↦ simpleComm k' (fun t ↦ f t ^ n)).prod ∈
              Group.lowerCentralSeriesOne G (k' + 1) := by
          intro M_list
          induction M_list with
          | nil => simp [one_mem]
          | cons f fs ihfs =>
            simp only [List.map_cons, List.prod_cons]
            exact mul_mem (simpleComm_mem k' _) ihfs
        have hmem_lcs : (W_pos.map fun a ↦ a ^ n).prod ∈
            Group.lowerCentralSeriesOne G (k' + 1) := hprod_eq ▸ hmem_list L
        have hstep : ∀ (M_list : List (Fin (k' + 1) → G)),
            (QuotientGroup.mk
              ⟨(M_list.map fun f ↦ simpleComm k' (fun t ↦ f t ^ n)).prod, hmem_list M_list⟩ :
              Group.LowerCentralFactor G (k' + 1)) =
              ((M_list.map (simpleCommFactor k')).prod) ^ (n ^ w) := by
          intro M_list
          induction M_list with
          | nil =>
            have : (⟨(([] : List (Fin (k' + 1) → G)).map
                  fun f ↦ simpleComm k' (fun t ↦ f t ^ n)).prod, hmem_list []⟩ :
                ↥(Group.lowerCentralSeriesOne G (k' + 1))) = 1 := by ext; simp
            rw [this, List.map_nil, List.prod_nil, one_pow]; rfl
          | cons f fs ihfs =>
            have hmul_sub : (⟨((f :: fs).map fun f ↦ simpleComm k' (fun t ↦ f t ^ n)).prod,
                hmem_list (f :: fs)⟩ : ↥(Group.lowerCentralSeriesOne G (k' + 1))) =
                ⟨simpleComm k' (fun t ↦ f t ^ n), simpleComm_mem k' _⟩ *
                ⟨(fs.map fun f ↦ simpleComm k' (fun t ↦ f t ^ n)).prod, hmem_list fs⟩ :=
              Subtype.ext (by simp only [List.map_cons, List.prod_cons]; rfl)
            rw [hmul_sub, QuotientGroup.mk_mul, ihfs]
            have hsf : (QuotientGroup.mk ⟨simpleComm k' (fun t ↦ f t ^ n),
                simpleComm_mem k' _⟩ : Group.LowerCentralFactor G (k' + 1)) =
                (simpleCommFactor k' f) ^ (n ^ w) := by
              change simpleCommFactor k' (fun t ↦ f t ^ n) = _
              rw [simpleCommFactor_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              congr 2
            rw [hsf, List.map_cons, List.prod_cons, mul_pow]
        have hmk_y : (QuotientGroup.mk ⟨(W_pos.map fun a ↦ a ^ n).prod, hmem_lcs⟩ :
            Group.LowerCentralFactor G (k' + 1)) =
            (QuotientGroup.mk ⟨(M.sys.gen i) ^ q, hq_mem⟩) ^ (n ^ w) := by
          have hsub_eq : (⟨(W_pos.map fun a ↦ a ^ n).prod, hmem_lcs⟩ :
              ↥(Group.lowerCentralSeriesOne G (k' + 1))) =
              ⟨(L.map fun f ↦ simpleComm k' (fun t ↦ f t ^ n)).prod, hmem_list L⟩ := by
            ext; exact hprod_eq
          rw [hsub_eq, hstep L, hL_eq]
        have hgen_mem : (M.sys.gen i) ^ (q * n ^ w) ∈ Group.lowerCentralSeriesOne G (k' + 1) := by
          rw [pow_mul]; exact pow_mem hq_mem _
        have hmk_gen : (QuotientGroup.mk ⟨(M.sys.gen i) ^ (q * n ^ w), hgen_mem⟩ :
            Group.LowerCentralFactor G (k' + 1)) =
            (QuotientGroup.mk ⟨(M.sys.gen i) ^ q, hq_mem⟩) ^ (n ^ w) := by
          rw [← QuotientGroup.mk_pow]; congr 1; ext
          change (M.sys.gen i) ^ (q * n ^ w) = ((M.sys.gen i) ^ q) ^ (n ^ w)
          rw [pow_mul]
        have hquo_eq : (QuotientGroup.mk ⟨(M.sys.gen i) ^ (q * n ^ w), hgen_mem⟩ :
            Group.LowerCentralFactor G (k' + 1)) =
            QuotientGroup.mk ⟨(W_pos.map fun a ↦ a ^ n).prod, hmem_lcs⟩ :=
          hmk_gen.trans hmk_y.symm
        rw [QuotientGroup.eq] at hquo_eq
        have hz_mem : (((M.sys.gen i) ^ (q * n ^ w))⁻¹ * (W_pos.map fun a ↦ a ^ n).prod) ∈
            Group.lowerCentralSeriesOne G (w + 1) := by
          have h1 : (((M.sys.gen i) ^ (q * n ^ w))⁻¹ * (W_pos.map fun a ↦ a ^ n).prod) ∈
              Group.lowerCentralSeriesOne G (k' + 2) := hquo_eq
          rwa [show k' + 2 = w + 1 by omega] at h1
        have hy_eq : (W_pos.map fun a ↦ a ^ n).prod =
            (M.sys.gen i) ^ (q * n ^ w) *
              (((M.sys.gen i) ^ (q * n ^ w))⁻¹ * (W_pos.map fun a ↦ a ^ n).prod) := by group
        rw [hy_eq, HallGroup.dilate_def, M.coordReal_mul_isolator_eq w _ _
          ((Group.lowerCentralSeriesOne G (w + 1)).le_isolator hz_mem) j hwt_j]
        dsimp only [HallGroup.coordReal_def]
        rw [← zpow_natCast (M.sys.gen i), M.sys.evalProd_symm_gen_zpow i ((q * n ^ w : ℕ) : ℤ)]
        by_cases hji : j = i
        · rcases hji with rfl
          simp only [Pi.single_eq_same, ↓reduceIte, one_div, inv_pow]
          push_cast
          change ((n : ℝ) ^ w)⁻¹ * ((q : ℝ) * (n : ℝ) ^ w) = (q : ℝ)
          rw [mul_comm (q : ℝ), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hn0), one_mul]
        · simp [hji]
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hconst))
    have hc_neg_coord : ∀ j : Fin M.sys.dim, j.val ≤ i.val →
        c_neg j = if j = i then -(q : ℝ) else 0 := by
      intro j hj
      have h0 : M.carnotMul c_pos c_neg j = 0 := by
        dsimp only [c_neg]; rw [M.carnotMul_inv]; rfl
      have hpa : ∀ a : Fin M.sys.dim, a.val < i.val → c_pos a = 0 := fun a ha ↦ by
        rw [hc_pos_coord a (by omega)]
        simp [Fin.ne_of_lt ha]
      rw [M.carnotMul_eq_add_of_left_zero i c_pos c_neg hpa j hj, hc_pos_coord j hj] at h0
      split_ifs at h0 ⊢ <;> linarith
    exact ⟨q, W_pos.length, c_pos, c_neg, hq1, Nat.cast_nonneg _, rfl, hc_pos_ball, hc_neg_ball,
      hc_pos_coord, hc_neg_coord⟩
  choose q_f R_f c_pos c_neg hq_f hR_f hc_inv hc_pos_ball hc_neg_ball hc_pos_coord hc_neg_coord
    using hbasis_ray
  have hpeel : ∀ m : ℕ, m ≤ M.sys.dim →
      ∃ (K_m A_m : ℝ), 1 ≤ K_m ∧ 1 ≤ A_m ∧
        ∀ (R : ℝ) (x : Fin M.sys.dim → ℝ), 0 ≤ R →
          (∀ l : Fin M.sys.dim, |x l| ≤ R ^ M.sys.wt l) →
          ∃ v : Fin M.sys.dim → ℝ, v ∈ M.carnotBall s (K_m * R) ∧
            (∀ j : Fin M.sys.dim, j.val < m → M.carnotMul (M.carnotInv v) x j = 0) ∧
            (∀ l : Fin M.sys.dim,
              |M.carnotMul (M.carnotInv v) x l| ≤ (A_m * R) ^ M.sys.wt l) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, 1, le_rfl, le_rfl, fun R x hR hx ↦ ⟨0, M.zero_mem_carnotBall s (by linarith),
        fun j hj ↦ (Nat.not_lt_zero _ hj).elim, fun l ↦ by
          simpa [M.carnotInv_zero, M.zero_carnotMul] using hx l⟩⟩
    | succ m ih =>
      intro hm
      obtain ⟨K₀, A₀, hK₀1, hA₀1, hih⟩ := ih (Nat.le_of_succ_le hm)
      let i : Fin M.sys.dim := ⟨m, hm⟩
      let w : ℕ := M.sys.wt i
      have hw_ne : w ≠ 0 := by have := M.sys.wt_pos i; omega
      have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast M.sys.wt_pos i
      have hqi_pos : (0 : ℝ) < (q_f i : ℝ) := by exact_mod_cast hq_f i
      let B_c : ℝ := 1 + ∑ l : Fin M.sys.dim, (|c_pos i l| + |c_neg i l|)
      have hBc1 : 1 ≤ B_c := by
        dsimp only [B_c]
        have : 0 ≤ ∑ l : Fin M.sys.dim, (|c_pos i l| + |c_neg i l|) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        linarith
      have hc_bd (l : Fin M.sys.dim) : |c_pos i l| ≤ B_c ∧ |c_neg i l| ≤ B_c := by
        have hle := Finset.single_le_sum
          (f := fun j : Fin M.sys.dim ↦ |c_pos i j| + |c_neg i j|)
          (fun _ _ ↦ by positivity) (Finset.mem_univ l)
        have ha : 0 ≤ |c_pos i l| := abs_nonneg _
        have hb : 0 ≤ |c_neg i l| := abs_nonneg _
        dsimp only [B_c]; exact ⟨by linarith, by linarith⟩
      let K_step : ℝ := R_f i * A₀
      let K₁ : ℝ := K₀ + K_step
      let R_box : ℝ := max (B_c * A₀) A₀
      let A₁ : ℝ := C_mul * R_box
      have hK₁1 : 1 ≤ K₁ := by
        dsimp only [K₁, K_step]
        have : 0 ≤ R_f i * A₀ := mul_nonneg (hR_f i) (by linarith)
        linarith
      have hA₁1 : 1 ≤ A₁ := by
        have : 1 ≤ R_box := le_trans hA₀1 (le_max_right _ _)
        dsimp only [A₁]; nlinarith
      refine ⟨K₁, A₁, hK₁1, hA₁1, fun R x hR hx ↦ ?_⟩
      obtain ⟨v, hv_ball, hv_zero, hv_bd⟩ := hih R x hR hx
      set y := M.carnotMul (M.carnotInv v) x
      let val : ℝ := y i
      let t : ℝ := (|val| / (q_f i : ℝ)) ^ ((1 : ℝ) / (w : ℝ))
      have ht_nn : 0 ≤ t := Real.rpow_nonneg (div_nonneg (abs_nonneg _) hqi_pos.le) _
      have ht_pow : t ^ w = |val| / (q_f i : ℝ) := by
        dsimp only [t]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (abs_nonneg _) hqi_pos.le),
          one_div_mul_cancel hw_pos.ne', Real.rpow_one]
      have ht_le : t ≤ A₀ * R := by
        have hval_le : |val| ≤ (A₀ * R) ^ w := hv_bd i
        have hq_ge1 : (1 : ℝ) ≤ (q_f i : ℝ) := by exact_mod_cast hq_f i
        have hdiv_le : |val| / (q_f i : ℝ) ≤ (A₀ * R) ^ w := by
          calc |val| / (q_f i : ℝ) ≤ |val| / 1 :=
                div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hq_ge1
            _ = |val| := div_one _
            _ ≤ (A₀ * R) ^ w := hval_le
        have hpow_le : t ^ w ≤ (A₀ * R) ^ w := by rwa [ht_pow]
        by_contra hlt
        push Not at hlt
        have hstrict := pow_lt_pow_left₀ hlt (mul_nonneg (by linarith) hR) hw_ne
        linarith
      let d_base : Fin M.sys.dim → ℝ := if 0 ≤ val then c_neg i else c_pos i
      let d_inv_base : Fin M.sys.dim → ℝ := if 0 ≤ val then c_pos i else c_neg i
      have hd_inv_rel : d_base = M.carnotInv d_inv_base := by
        dsimp only [d_base, d_inv_base]
        split_ifs
        · exact hc_inv i
        · rw [hc_inv i, M.carnotInv_inv]
      let d : Fin M.sys.dim → ℝ := M.dilate t d_base
      let d_inv : Fin M.sys.dim → ℝ := M.dilate t d_inv_base
      have hd_eq_inv : d = M.carnotInv d_inv := by
        dsimp only [d, d_inv]; rw [hd_inv_rel, M.dilate_carnotInv]
      have hd_inv_ball : d_inv ∈ M.carnotBall s (K_step * R) := by
        have hbase_ball : d_inv_base ∈ M.carnotBall s (R_f i) := by
          dsimp only [d_inv_base]; split_ifs
          · exact hc_pos_ball i
          · exact hc_neg_ball i
        have h1 := M.dilate_mem_carnotBall s ht_nn hbase_ball
        refine M.carnotBall_mono s ?_ h1
        dsimp only [K_step]
        calc t * R_f i ≤ (A₀ * R) * R_f i := mul_le_mul_of_nonneg_right ht_le (hR_f i)
          _ = R_f i * A₀ * R := by ring
      have hd_coord (j : Fin M.sys.dim) (hj : j.val ≤ m) :
          d j = if j = i then -val else 0 := by
        dsimp only [d, HallGroup.dilate_def, d_base]
        by_cases hval : 0 ≤ val
        · simp only [hval, ↓reduceIte]
          rw [hc_neg_coord i j hj]
          by_cases hji : j = i
          · subst hji
            simp only [↓reduceIte]
            change t ^ w * -(q_f i : ℝ) = -val
            rw [ht_pow, abs_of_nonneg hval]
            field_simp [hqi_pos.ne']
          · simp [hji]
        · simp only [hval, ↓reduceIte]
          rw [hc_pos_coord i j hj]
          by_cases hji : j = i
          · subst hji
            simp only [↓reduceIte]
            change t ^ w * (q_f i : ℝ) = -val
            rw [ht_pow, abs_of_neg (lt_of_not_ge hval)]
            field_simp [hqi_pos.ne']
          · simp [hji]
      refine ⟨M.carnotMul v d_inv, ?_, ?_, ?_⟩
      · rw [show K₁ * R = K₀ * R + K_step * R by dsimp only [K₁]; ring]
        exact M.carnotBall_mul_subset s hv_ball hd_inv_ball
      · intro j hj
        rw [M.carnotInv_mul, ← hd_eq_inv, M.carnotMul_assoc]
        have hda : ∀ a : Fin M.sys.dim, a.val < i.val → d a = 0 := fun a ha ↦ by
          rw [hd_coord a (by dsimp only [i] at ha; omega)]
          simp [Fin.ne_of_lt ha]
        rw [M.carnotMul_eq_add_of_left_zero i d y hda j (by dsimp only [i]; omega)]
        by_cases hjm : j.val < m
        · have hjne : j ≠ i := fun h ↦ by subst h; dsimp only [i] at hjm; omega
          rw [hd_coord j (by omega)]
          simp only [hjne, ↓reduceIte, zero_add]
          exact hv_zero j hjm
        · have hji : j = i := Fin.ext (by dsimp only [i]; omega)
          subst hji
          rw [hd_coord i (by dsimp only [i]; omega)]
          simp only [↓reduceIte]
          dsimp only [val]; ring
      · intro l
        rw [M.carnotInv_mul, ← hd_eq_inv, M.carnotMul_assoc]
        have hd_box (j : Fin M.sys.dim) : |d j| ≤ (R_box * R) ^ M.sys.wt j := by
          dsimp only [d, HallGroup.dilate_def]
          rw [abs_mul, abs_pow, abs_of_nonneg ht_nn]
          have hbase_le : |d_base j| ≤ B_c := by
            dsimp only [d_base]; split_ifs
            · exact (hc_bd j).2
            · exact (hc_bd j).1
          have hwj_ne : M.sys.wt j ≠ 0 := by have := M.sys.wt_pos j; omega
          have hBc_pow : B_c ≤ B_c ^ M.sys.wt j := le_self_pow₀ hBc1 hwj_ne
          have h1 : t ^ M.sys.wt j * |d_base j| ≤ (A₀ * R) ^ M.sys.wt j * B_c ^ M.sys.wt j :=
            mul_le_mul (pow_le_pow_left₀ ht_nn ht_le _) (hbase_le.trans hBc_pow) (abs_nonneg _)
              (pow_nonneg (mul_nonneg (by linarith) hR) _)
          calc t ^ M.sys.wt j * |d_base j|
              ≤ (A₀ * R) ^ M.sys.wt j * B_c ^ M.sys.wt j := h1
            _ = (B_c * A₀ * R) ^ M.sys.wt j := by rw [← mul_pow]; congr 1; ring
            _ ≤ (R_box * R) ^ M.sys.wt j :=
                pow_le_pow_left₀ (by positivity)
                  (mul_le_mul_of_nonneg_right (le_max_left _ _) hR) _
        have hy_box (j : Fin M.sys.dim) : |y j| ≤ (R_box * R) ^ M.sys.wt j :=
          (hv_bd j).trans (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hR) _)
        have hmul := hC_mul (R_box * R) (by positivity) d y hd_box hy_box l
        have hwl_ne : M.sys.wt l ≠ 0 := by have := M.sys.wt_pos l; omega
        have hC_le : C_mul ≤ C_mul ^ M.sys.wt l := le_self_pow₀ hC_mul1 hwl_ne
        calc |M.carnotMul d y l|
            ≤ C_mul * (R_box * R) ^ M.sys.wt l := hmul
          _ ≤ C_mul ^ M.sys.wt l * (R_box * R) ^ M.sys.wt l :=
              mul_le_mul_of_nonneg_right hC_le (pow_nonneg (by positivity) _)
          _ = (A₁ * R) ^ M.sys.wt l := by rw [← mul_pow]; congr 1; dsimp only [A₁]; ring
  obtain ⟨K, _, hK1, _, hK⟩ := hpeel M.sys.dim le_rfl
  refine ⟨K, hK1, fun R x hR hx ↦ ?_⟩
  obtain ⟨v, hv_ball, hv_zero, _⟩ := hK R x hR hx
  have hzero : M.carnotMul (M.carnotInv v) x = 0 := funext fun j ↦ hv_zero j j.isLt
  have hxv : x = v := by
    calc x = M.carnotMul 0 x := (M.zero_carnotMul x).symm
      _ = M.carnotMul (M.carnotMul v (M.carnotInv v)) x := by rw [M.carnotMul_inv]
      _ = M.carnotMul v (M.carnotMul (M.carnotInv v) x) := M.carnotMul_assoc _ _ _
      _ = M.carnotMul v 0 := by rw [hzero]
      _ = v := M.carnotMul_zero v
  rwa [hxv]

end BallBox

end PaperLib.GroupTheory.Growth
