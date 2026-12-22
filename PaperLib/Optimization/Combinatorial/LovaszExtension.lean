module

public import PaperLib.Optimization.Combinatorial.Greedy
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Fin.Tuple.Sort

/-!
# The Lovász Extension and Lovász's Submodularity–Convexity Equivalence

This module develops Lovász's positively homogeneous extension of a finite set function and proves
Lovász's characterization of submodularity via convexity of the extension:

* **Tie-breaking independence and definition**: any two nonincreasing enumerations of a weight
  vector `w : E → K` produce identical greedy inner products (`sum_mul_greedyVec_eq_of_antitone`),
  yielding the canonical `lovaszExtension` `f̂ : (E → K) → K` (requiring no `[DecidableEq E]`).
* **Algebraic and polyhedral properties**: `{0, 1}`-indicator evaluation
  (`lovaszExtension_indicator`, `lovaszExtension_indicator_of_map_empty`), positive homogeneity
  (`lovaszExtension_smul_nonneg`), constant-shift equivariance (`lovaszExtension_add_const`), and
  the support-function upper bound over `basePolyhedron f`
  (`sum_mul_le_lovaszExtension_of_mem_basePolyhedron`).
* **Lovász's submodularity–convexity equivalence**: equivalence of submodularity, base-polyhedron
  containment of all greedy vectors, subadditivity of `lovaszExtension`, and convexity of
  `lovaszExtension` on `E → ℝ` (`isSubmodular_iff_forall_greedyVec_mem_basePolyhedron`,
  `isSubmodular_iff_lovaszExtension_subadditive`, `convexOn_lovaszExtension_iff_subadditive`,
  `isSubmodular_iff_convexOn_lovaszExtension`, `lovasz_submodular_convex_tfae`).
* **Non-vacuity and separation witnesses**: explicit `Fin 2` witnesses demonstrating a normalized
  submodular function with convex Lovász extension alongside a normalized monotone function whose
  Lovász extension fails to be convex.

## Main declarations

* `sum_mul_greedyVec_eq_of_antitone`, `lovaszExtension`, `lovaszExtension_def`,
  `lovaszExtension_eq_sum_greedyVec`.
* `lovaszExtension_indicator`, `lovaszExtension_indicator_of_map_empty`,
  `lovaszExtension_smul_nonneg`, `lovaszExtension_add_const`,
  `sum_mul_le_lovaszExtension_of_mem_basePolyhedron`.
* `isSubmodular_iff_forall_greedyVec_mem_basePolyhedron`,
  `isSubmodular_iff_lovaszExtension_subadditive`, `convexOn_lovaszExtension_iff_subadditive`,
  `isSubmodular_iff_convexOn_lovaszExtension`, `TauCeti.IsSubmodular.convexOn_lovaszExtension`,
  `lovasz_submodular_convex_tfae`.
* `exists_isSubmodular_convexOn_lovaszExtension_fin_two`,
  `exists_not_convexOn_lovaszExtension_fin_two`.

## References

* Michał Boczek, Ondrej Hutník, Marek Kaluszka, *Choquet-Sugeno-like operator based on relation
  and conditional aggregation operators*, arXiv:2102.00064 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped BigOperators

/-! ### Definition and tie-breaking independence of the Lovász extension -/

section LovaszDef

variable {E K : Type*} [Fintype E] [CommRing K] [LinearOrder K]

/-- **Independence of tie-breaking**: any two nonincreasing enumerations `σ : Fin n ≃ E` and
`τ : Fin m ≃ E` of `w : E → K` produce identical greedy inner products with `f`. -/
theorem sum_mul_greedyVec_eq_of_antitone [DecidableEq E] (f : Finset E → K) {w : E → K} {n m : ℕ}
    {σ : Fin n ≃ E} {τ : Fin m ≃ E} (hσ : Antitone (w ∘ σ)) (hτ : Antitone (w ∘ τ)) :
    ∑ e : E, w e * greedyVec f σ e = ∑ e : E, w e * greedyVec f τ e := by
  have hnm : n = m := Fin.equiv_iff_eq.mp ⟨σ.trans τ.symm⟩
  subst hnm
  let π : Equiv.Perm (Fin n) := τ.trans σ.symm
  have hwt_fun : (w ∘ σ) ∘ ⇑(Equiv.refl (Fin n)) = (w ∘ σ) ∘ ⇑π :=
    Tuple.unique_antitone hσ (by simpa [Function.comp_def, π] using hτ)
  have hwt : ∀ i : Fin n, w (σ i) = w (τ i) := fun i ↦ by
    simpa [Function.comp_def, π] using congrFun hwt_fun i
  cases n with
  | zero => have : IsEmpty E := σ.symm.isEmpty; simp
  | succ d =>
    let f₀ : Finset E → K := fun S ↦ f S - f ∅
    have hf₀ : f₀ ∅ = 0 := sub_self _
    rw [← greedyVec_sub_const f (f ∅) σ, ← greedyVec_sub_const f (f ∅) τ,
      sum_mul_eq_sum_sub_mul_chainPrefix σ w (greedyVec f₀ σ),
      sum_mul_eq_sum_sub_mul_chainPrefix τ w (greedyVec f₀ τ)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sum_greedyVec_chainPrefix_of_map_empty hf₀ σ,
        sum_greedyVec_chainPrefix_of_map_empty hf₀ τ, hwt j.castSucc, hwt j.succ]
      by_cases heq : w (τ j.castSucc) = w (τ j.succ)
      · rw [heq, sub_self, zero_mul, zero_mul]
      · have hlt : w (τ j.succ) < w (τ j.castSucc) :=
          lt_of_le_of_ne (hτ (Fin.castSucc_le_succ j)) (Ne.symm heq)
        have hmem : ∀ (ρ : Fin (d + 1) ≃ E), Antitone (w ∘ ρ) →
            (∀ i, w (ρ i) = w (τ i)) → ∀ e : E,
              e ∈ chainPrefix ρ j.castSucc.succ ↔ w (τ j.castSucc) ≤ w e := fun ρ hρ hρw e ↦ by
          rw [mem_chainPrefix_iff, Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff]
          refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
          · have hle' : ρ.symm e ≤ j.castSucc := Fin.le_iff_val_le_val.mpr (by simpa using hle)
            simpa [hρw j.castSucc] using hρ hle'
          · by_contra hnot
            have hge' : j.succ ≤ ρ.symm e :=
              Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Nat.lt_of_not_le hnot))
            exact (hlt.trans_le hge).not_ge (by simpa [hρw j.succ] using hρ hge')
        have hpref : chainPrefix σ j.castSucc.succ = chainPrefix τ j.castSucc.succ := by
          ext e; rw [hmem σ hσ hwt e, hmem τ hτ (fun _ ↦ rfl) e]
        rw [hpref]
    · rw [sum_greedyVec_univ_of_map_empty hf₀ σ, sum_greedyVec_univ_of_map_empty hf₀ τ,
        hwt (Fin.last d)]

/-- The **Lovász extension** `f̂(w) = ∑ e, w e * greedyVec f σ e` of `f : Finset E → K`. -/
noncomputable def lovaszExtension (f : Finset E → K) (w : E → K) : K := by
  classical
  exact ∑ e : E, w e * greedyVec f (exists_equiv_antitone w).choose e

/-- Explicit formula for `lovaszExtension` along `(exists_equiv_antitone w).choose`. -/
theorem lovaszExtension_def [DecidableEq E] (f : Finset E → K) (w : E → K) :
    lovaszExtension f w = ∑ e : E, w e * greedyVec f (exists_equiv_antitone w).choose e := by
  dsimp only [lovaszExtension]
  refine Finset.sum_congr rfl fun e _ ↦ congrArg (w e * ·) ?_
  obtain rfl : Classical.decEq E = ‹DecidableEq E› := Subsingleton.elim _ _
  rfl

/-- `lovaszExtension f w` equals `∑ e, w e * greedyVec f σ e` for any nonincreasing `σ`. -/
theorem lovaszExtension_eq_sum_greedyVec [DecidableEq E] (f : Finset E → K) {w : E → K} {n : ℕ}
    {σ : Fin n ≃ E} (hwσ : Antitone (w ∘ σ)) :
    lovaszExtension f w = ∑ e : E, w e * greedyVec f σ e := by
  rw [lovaszExtension_def]
  exact sum_mul_greedyVec_eq_of_antitone f (exists_equiv_antitone w).choose_spec hwσ

/-- Evaluating `lovaszExtension f` at the zero vector yields `0`. -/
@[simp, grind =]
theorem lovaszExtension_zero (f : Finset E → K) : lovaszExtension f (0 : E → K) = 0 := by
  classical
  simp [lovaszExtension_def]

/-- `lovaszExtension` distributes over pointwise addition of set functions. -/
@[simp]
theorem lovaszExtension_add_left (f g : Finset E → K) (w : E → K) :
    lovaszExtension (fun S ↦ f S + g S) w = lovaszExtension f w + lovaszExtension g w := by
  classical
  simp only [lovaszExtension_def, greedyVec_add, mul_add, Finset.sum_add_distrib]

/-- The Lovász extension of any constant set function is identically zero. -/
@[simp]
theorem lovaszExtension_const_left (c : K) (w : E → K) :
    lovaszExtension (fun _ : Finset E ↦ c) w = 0 := by
  classical
  simp [lovaszExtension_def]

end LovaszDef

/-! ### Indicator evaluation, positive homogeneity, and constant shift -/

section LovaszOrderedRing

variable {E K : Type*} [Fintype E] [CommRing K] [LinearOrder K] [IsOrderedRing K]

/-- Evaluating `lovaszExtension f` at the `{0, 1}`-indicator of `S` recovers `f S - f ∅`. -/
theorem lovaszExtension_indicator [DecidableEq E] (f : Finset E → K) (S : Finset E) :
    lovaszExtension f (fun e ↦ if e ∈ S then 1 else 0) = f S - f ∅ := by
  by_cases h10 : (1 : K) = 0
  · have : Subsingleton K := subsingleton_of_zero_eq_one h10.symm
    exact Subsingleton.elim _ _
  · have h01 : (0 : K) < 1 := lt_of_le_of_ne zero_le_one (Ne.symm h10)
    let w : E → K := fun e ↦ if e ∈ S then 1 else 0
    obtain ⟨σ, hwσ⟩ := exists_equiv_antitone w
    obtain ⟨hk, hpref⟩ := chainPrefix_eq_of_gt σ w hwσ S fun x hx y hy ↦ by
      simpa [w, hx, hy] using h01
    rw [lovaszExtension_eq_sum_greedyVec f hwσ]
    have hsum : ∑ e : E, w e * greedyVec f σ e = ∑ e ∈ S, greedyVec f σ e := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · exact Finset.sum_congr rfl fun e he ↦ by simp [w, he]
      · intro e _ he; simp [w, he]
    rw [hsum, ← hpref, sum_greedyVec_chainPrefix]

/-- When `f ∅ = 0`, `lovaszExtension f` extends `f` on `{0, 1}`-indicator vectors. -/
theorem lovaszExtension_indicator_of_map_empty [DecidableEq E] {f : Finset E → K} (h0 : f ∅ = 0)
    (S : Finset E) :
    lovaszExtension f (fun e ↦ if e ∈ S then 1 else 0) = f S := by
  rw [lovaszExtension_indicator, h0, sub_zero]

/-- **Positive homogeneity**: for `0 ≤ c`, `lovaszExtension f (c • w) = c * lovaszExtension f w`. -/
theorem lovaszExtension_smul_nonneg (f : Finset E → K) {c : K} (hc : 0 ≤ c) (w : E → K) :
    lovaszExtension f (c • w) = c * lovaszExtension f w := by
  classical
  obtain ⟨σ, hwσ⟩ := exists_equiv_antitone w
  have hcwσ : Antitone ((c • w) ∘ σ) := fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hwσ hij) hc
  rw [lovaszExtension_eq_sum_greedyVec f hcwσ, lovaszExtension_eq_sum_greedyVec f hwσ,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Pi.smul_apply, mul_assoc]

/-- **Constant-shift equivariance**: adding a constant vector `c` shifts `lovaszExtension f w` by
`c * (f Finset.univ - f ∅)`. -/
theorem lovaszExtension_add_const (f : Finset E → K) (w : E → K) (c : K) :
    lovaszExtension f (fun e ↦ w e + c) = lovaszExtension f w + c * (f Finset.univ - f ∅) := by
  classical
  obtain ⟨σ, hwσ⟩ := exists_equiv_antitone w
  have hwcσ : Antitone ((fun e ↦ w e + c) ∘ σ) := fun _ _ hij ↦ add_le_add_left (hwσ hij) c
  rw [lovaszExtension_eq_sum_greedyVec f hwcσ, lovaszExtension_eq_sum_greedyVec f hwσ]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, sum_greedyVec_univ]

/-- Whenever `f ∅ = 0` and `x ∈ basePolyhedron f`, `∑ e, w e * x e ≤ lovaszExtension f w`. -/
theorem sum_mul_le_lovaszExtension_of_mem_basePolyhedron {f : Finset E → K} (h0 : f ∅ = 0)
    (w : E → K) {x : E → K} (hx : x ∈ basePolyhedron f) :
    ∑ e : E, w e * x e ≤ lovaszExtension f w := by
  classical
  obtain ⟨σ, hwσ⟩ := exists_equiv_antitone w
  rw [lovaszExtension_eq_sum_greedyVec f hwσ]
  exact sum_mul_le_sum_mul_greedyVec_of_mem_basePolyhedron h0 hwσ hx

end LovaszOrderedRing

/-! ### Lovász's submodularity–convexity equivalence -/

section LovaszSubmodularConvex

private lemma antitone_indicator_of_sep {E K : Type*} [DecidableEq E] [CommRing K] [LinearOrder K]
    [IsOrderedRing K] {n : ℕ} {σ : Fin n ≃ E} {g : E → K} (hgσ : Antitone (g ∘ σ)) (A : Finset E)
    (hsep : ∀ x ∈ A, ∀ y ∉ A, g y < g x) :
    Antitone ((fun e ↦ if e ∈ A then (1 : K) else 0) ∘ σ) := fun i j hij ↦ by
  dsimp only [Function.comp_apply]
  by_cases hj : σ j ∈ A
  · have hi : σ i ∈ A := by by_contra hi; exact (hsep (σ j) hj (σ i) hi).not_ge (hgσ hij)
    rw [ite_eq_left hj, ite_eq_left hi]
  · rw [ite_eq_right hj]
    by_cases hi : σ i ∈ A
    · rw [ite_eq_left hi]; exact zero_le_one
    · rw [ite_eq_right hi]

variable {E : Type*} [Fintype E]

private lemma subadditive_of_forall_greedyVec_mem_basePolyhedron [DecidableEq E] {K : Type*}
    [CommRing K] [LinearOrder K] [IsOrderedRing K] {f : Finset E → K} (h0 : f ∅ = 0)
    (hB : ∀ σ : Fin (Fintype.card E) ≃ E, greedyVec f σ ∈ basePolyhedron f) (u v : E → K) :
    lovaszExtension f (u + v) ≤ lovaszExtension f u + lovaszExtension f v := by
  obtain ⟨τ, hτ⟩ := exists_equiv_antitone (u + v)
  rw [lovaszExtension_eq_sum_greedyVec f hτ]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  exact add_le_add (sum_mul_le_lovaszExtension_of_mem_basePolyhedron h0 u (hB τ))
    (sum_mul_le_lovaszExtension_of_mem_basePolyhedron h0 v (hB τ))

private lemma submodular_of_lovaszExtension_subadditive [DecidableEq E] {K : Type*} [CommRing K]
    [LinearOrder K] [IsStrictOrderedRing K] {f : Finset E → K} (h0 : f ∅ = 0)
    (hsub : ∀ u v : E → K, lovaszExtension f (u + v) ≤ lovaszExtension f u + lovaszExtension f v) :
    TauCeti.IsSubmodular f := by
  rw [TauCeti.isSubmodular_def]
  intro S T
  let ind : Finset E → E → K := fun A e ↦ if e ∈ A then 1 else 0
  let g : E → K := ind (S ∪ T) + ind (S ∩ T)
  obtain ⟨σ, hgσ⟩ := exists_equiv_antitone g
  have hsub_inter : S ∩ T ⊆ S ∪ T := Finset.inter_subset_left.trans Finset.subset_union_left
  have huσ : Antitone (ind (S ∪ T) ∘ σ) :=
    antitone_indicator_of_sep hgσ (S ∪ T) fun x hx y hy ↦ by
      dsimp only [g, Pi.add_apply, ind]
      rw [ite_eq_right hy, ite_eq_right (fun h ↦ hy (hsub_inter h)), add_zero, ite_eq_left hx]
      by_cases hxI : x ∈ S ∩ T
      · rw [ite_eq_left hxI]; exact add_pos zero_lt_one zero_lt_one
      · rw [ite_eq_right hxI, add_zero]; exact zero_lt_one
  have hiσ : Antitone (ind (S ∩ T) ∘ σ) :=
    antitone_indicator_of_sep hgσ (S ∩ T) fun x hx y hy ↦ by
      dsimp only [g, Pi.add_apply, ind]
      rw [ite_eq_left (hsub_inter hx), ite_eq_left hx, ite_eq_right hy, add_zero]
      by_cases hyU : y ∈ S ∪ T
      · rw [ite_eq_left hyU]; exact lt_add_of_pos_right 1 zero_lt_one
      · rw [ite_eq_right hyU]; exact add_pos zero_lt_one zero_lt_one
  have hg_eval : lovaszExtension f g = f (S ∪ T) + f (S ∩ T) := by
    rw [lovaszExtension_eq_sum_greedyVec f hgσ]
    simp only [g, Pi.add_apply, add_mul, Finset.sum_add_distrib,
      ← lovaszExtension_eq_sum_greedyVec f huσ, ← lovaszExtension_eq_sum_greedyVec f hiσ]
    dsimp only [ind]
    rw [lovaszExtension_indicator_of_map_empty h0, lovaszExtension_indicator_of_map_empty h0]
  have hg_eq : g = ind S + ind T := by
    ext e; by_cases heS : e ∈ S <;> by_cases heT : e ∈ T <;> simp [g, ind, heS, heT, add_comm]
  calc
    f (S ⊔ T) + f (S ⊓ T) = lovaszExtension f (ind S + ind T) := by rw [← hg_eq, hg_eval]
    _ ≤ lovaszExtension f (ind S) + lovaszExtension f (ind T) := hsub (ind S) (ind T)
    _ = f S + f T := by
      dsimp only [ind]
      rw [lovaszExtension_indicator_of_map_empty h0, lovaszExtension_indicator_of_map_empty h0]

/-- Over any strictly linearly ordered commutative ring, a normalized `f` is submodular iff its
Lovász extension is subadditive. -/
theorem isSubmodular_iff_lovaszExtension_subadditive [DecidableEq E] {K : Type*} [CommRing K]
    [LinearOrder K] [IsStrictOrderedRing K] {f : Finset E → K} (h0 : f ∅ = 0) :
    TauCeti.IsSubmodular f ↔
      ∀ u v : E → K, lovaszExtension f (u + v) ≤ lovaszExtension f u + lovaszExtension f v :=
  ⟨fun hf ↦ subadditive_of_forall_greedyVec_mem_basePolyhedron h0
    (greedyVec_mem_basePolyhedron h0 hf), submodular_of_lovaszExtension_subadditive h0⟩

/-- Over any strictly linearly ordered commutative ring, a normalized `f` is submodular iff
`greedyVec f σ ∈ basePolyhedron f` for every `σ : Fin (Fintype.card E) ≃ E`. -/
theorem isSubmodular_iff_forall_greedyVec_mem_basePolyhedron [DecidableEq E] {K : Type*}
    [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {f : Finset E → K} (h0 : f ∅ = 0) :
    TauCeti.IsSubmodular f ↔
      ∀ σ : Fin (Fintype.card E) ≃ E, greedyVec f σ ∈ basePolyhedron f :=
  ⟨greedyVec_mem_basePolyhedron h0, fun hB ↦ submodular_of_lovaszExtension_subadditive h0
    (subadditive_of_forall_greedyVec_mem_basePolyhedron h0 hB)⟩

/-- Global convexity of `lovaszExtension f` on `E → ℝ` is equivalent to subadditivity. -/
theorem convexOn_lovaszExtension_iff_subadditive (f : Finset E → ℝ) :
    ConvexOn ℝ Set.univ (lovaszExtension f) ↔
      ∀ u v : E → ℝ, lovaszExtension f (u + v) ≤ lovaszExtension f u + lovaszExtension f v := by
  refine ⟨fun hconv u v ↦ ?_, fun hsub ↦ ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩⟩
  · have hmid := hconv.2 trivial trivial (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1) (x := u) (y := v)
    have hscale := mul_le_mul_of_nonneg_left hmid (by norm_num : (0 : ℝ) ≤ 2)
    rw [← lovaszExtension_smul_nonneg f (by norm_num : (0 : ℝ) ≤ 2)] at hscale
    have hvec : (2 : ℝ) • ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) = u + v := by
      ext e; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    have hrhs : (2 : ℝ) * ((1 / 2 : ℝ) • lovaszExtension f u +
        (1 / 2 : ℝ) • lovaszExtension f v) = lovaszExtension f u + lovaszExtension f v := by
      simp only [smul_eq_mul]; ring
    rwa [hvec, hrhs] at hscale
  · simpa only [lovaszExtension_smul_nonneg f ha, lovaszExtension_smul_nonneg f hb,
      smul_eq_mul] using hsub (a • u) (b • v)

/-- **Lovász's Submodularity–Convexity Theorem**: for `f : Finset E → ℝ` with `f ∅ = 0`, `f` is
submodular if and only if `lovaszExtension f` is convex on `E → ℝ`. -/
theorem isSubmodular_iff_convexOn_lovaszExtension [DecidableEq E] {f : Finset E → ℝ}
    (h0 : f ∅ = 0) :
    TauCeti.IsSubmodular f ↔ ConvexOn ℝ Set.univ (lovaszExtension f) :=
  (isSubmodular_iff_lovaszExtension_subadditive h0).trans
    (convexOn_lovaszExtension_iff_subadditive f).symm

/-- For normalized submodular `f : Finset E → ℝ`, `lovaszExtension f` is convex on `E → ℝ`. -/
theorem TauCeti.IsSubmodular.convexOn_lovaszExtension [DecidableEq E] {f : Finset E → ℝ}
    (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) :
    ConvexOn ℝ Set.univ (lovaszExtension f) :=
  (isSubmodular_iff_convexOn_lovaszExtension h0).mp hf

/-- **Lovász's Submodularity–Convexity Equivalence (`TFAE`)**. -/
theorem lovasz_submodular_convex_tfae [DecidableEq E] {f : Finset E → ℝ} (h0 : f ∅ = 0) :
    [TauCeti.IsSubmodular f,
      ∀ σ : Fin (Fintype.card E) ≃ E, greedyVec f σ ∈ basePolyhedron f,
      ∀ u v : E → ℝ, lovaszExtension f (u + v) ≤ lovaszExtension f u + lovaszExtension f v,
      ConvexOn ℝ Set.univ (lovaszExtension f)].TFAE := by
  tfae_have 1 ↔ 2 := isSubmodular_iff_forall_greedyVec_mem_basePolyhedron h0
  tfae_have 1 ↔ 3 := isSubmodular_iff_lovaszExtension_subadditive h0
  tfae_have 4 ↔ 3 := convexOn_lovaszExtension_iff_subadditive f
  tfae_finish

end LovaszSubmodularConvex

/-! ### Non-vacuity and separation witnesses on `Fin 2` -/

section Witnesses

/-- Positive non-vacuity witness: there exists a normalized submodular function on `Fin 2` whose
Lovász extension is convex on `Fin 2 → ℝ` and evaluates to `3` at `(3, 1)`. -/
theorem exists_isSubmodular_convexOn_lovaszExtension_fin_two :
    ∃ f : Finset (Fin 2) → ℝ, f ∅ = 0 ∧ TauCeti.IsSubmodular f ∧
      ConvexOn ℝ Set.univ (lovaszExtension f) ∧ lovaszExtension f ![3, 1] = 3 := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ (uniformCapOneFinTwo S : ℝ)
  have h0 : f ∅ = 0 := by simp [f]
  have hsub : TauCeti.IsSubmodular f := by
    rw [TauCeti.isSubmodular_def]; intro S T; dsimp only [f]
    exact_mod_cast isPolymatroidFn_uniformCapOneFinTwo.submodular.apply S T
  have hanti : Antitone ((![3, 1] : Fin 2 → ℝ) ∘ Equiv.refl (Fin 2)) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  refine ⟨f, h0, hsub, hsub.convexOn_lovaszExtension h0, ?_⟩
  rw [lovaszExtension_eq_sum_greedyVec f hanti, Fin.sum_univ_two]
  have hg0 : greedyVec f (Equiv.refl (Fin 2)) 0 = 1 := by
    rw [← Equiv.refl_apply 0, greedyVec_sigma]
    have hp1 : chainPrefix (Equiv.refl (Fin 2)) (0 : Fin 2).succ = {0} := by decide
    have hp0 : chainPrefix (Equiv.refl (Fin 2)) (0 : Fin 2).castSucc = ∅ := by decide
    rw [hp1, hp0]; norm_num [f, uniformCapOneFinTwo_apply]
  have hg1 : greedyVec f (Equiv.refl (Fin 2)) 1 = 0 := by
    rw [← Equiv.refl_apply 1, greedyVec_sigma]
    have hp2 : chainPrefix (Equiv.refl (Fin 2)) (1 : Fin 2).succ = {0, 1} := by decide
    have hp1 : chainPrefix (Equiv.refl (Fin 2)) (1 : Fin 2).castSucc = {0} := by decide
    rw [hp2, hp1]; norm_num [f, uniformCapOneFinTwo_apply]
  rw [hg0, hg1]; norm_num

/-- Separation witness for Lovász's theorem on `Fin 2`: a normalized monotone real set function
whose Lovász extension is not convex. -/
theorem exists_not_convexOn_lovaszExtension_fin_two :
    ∃ f : Finset (Fin 2) → ℝ, f ∅ = 0 ∧ Monotone f ∧
      ¬ ConvexOn ℝ Set.univ (lovaszExtension f) := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ (cardSqFinTwo S : ℝ)
  have h0 : f ∅ = 0 := by simp [f]
  refine ⟨f, h0, fun _ _ hST ↦ Int.cast_mono (monotone_cardSqFinTwo hST), ?_⟩
  rw [← isSubmodular_iff_convexOn_lovaszExtension h0]
  intro hsub
  have hbad := hsub.apply ({0} : Finset (Fin 2)) {1}
  have hu : ({0} : Finset (Fin 2)) ⊔ {1} = {0, 1} := by decide
  have hi : ({0} : Finset (Fin 2)) ⊓ {1} = ∅ := by decide
  rw [hu, hi] at hbad; norm_num [f, cardSqFinTwo_apply] at hbad

end Witnesses

end
