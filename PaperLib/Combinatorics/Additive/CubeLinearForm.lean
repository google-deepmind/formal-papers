module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Pi
public import TauCeti.Probability.Distributions.Uniform.Finite.Basic
public import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
public import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
public import TauCeti.Probability.Distributions.Uniform.Finite.Moments
public import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinate Supports, Separated Linear Forms, and Combinatorial Cube Density

This module develops foundational infrastructure for linear forms over finite prime fields
evaluated on combinatorial cubes `S ^ n ⊆ (Fin n → ZMod p)`:

1. **Coordinate support of linear forms (`LinearMap.zmodSupport`)**: For any linear functional
   `φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p`, `φ.zmodSupport` collects the coordinates
   `i : Fin n` with `φ (Pi.single i 1) ≠ 0`, yielding exact support-sum expansions, agreement
   on support, and algebraic support bounds.
2. **Separated families of linear forms (`LinearMap.IsSeparated`)**: A family `φ : ι → ...` is
   `r`-separated when every nonzero linear combination `∑ i, a i • φ i` has coordinate support
   of cardinality at least `r`, with monotonicity, injective reindexing, and linear-independence
   characterizations.
3. **Uniform cube density (`Finset.cubeDensity`)**: The normalized counting density
   `(#((Fintype.piFinset fun _ : Fin n ↦ S).filter P) : ℝ) / (S.card : ℝ) ^ n` of points in
   `S ^ n` satisfying `P`, bridged to `ProbabilityTheory.uniformOn` via
   `TauCeti.Probability.Distributions.Uniform.Finite`, together with disjoint-coordinate product
   factorization (`Finset.cubeDensity_and_eq_mul`, `Finset.cubeDensity_forall_mem_eq_prod`,
   `Finset.cubeDensity_forall_eq_prod`), the law of total probability over finite partitions
   (`Finset.cubeDensity_eq_sum_filter`), and exact coordinate-slice evaluation
   (`Finset.cubeDensity_forall_mem_eq`).

## Main declarations

* `LinearMap.zmodSupport`, `LinearMap.zmodSupport_def`, `LinearMap.mem_zmodSupport_iff`,
  `LinearMap.linearForm_apply_eq_sum`, `LinearMap.linearForm_apply_eq_sum_zmodSupport`,
  `LinearMap.eq_of_eqOn_zmodSupport`, `LinearMap.zmodSupport_add_subset`,
  `LinearMap.card_zmodSupport_add_le`, `LinearMap.zmodSupport_sub_subset`,
  `LinearMap.card_zmodSupport_sub_le`, `LinearMap.zmodSupport_sum_subset`,
  `LinearMap.zmodSupport_smul`, `LinearMap.zmodSupport_proj_of_one_lt`,
  `LinearMap.zmodSupport_proj`, `LinearMap.zmodSupport_eq_empty_iff`:
  coordinate support of `ZMod p`-linear forms.
* `LinearMap.IsSeparated`, `LinearMap.isSeparated_def`, `LinearMap.isSeparated_iff`,
  `LinearMap.IsSeparated.mono`, `LinearMap.IsSeparated.comp_injective`,
  `LinearMap.isSeparated_zero`, `LinearMap.isSeparated_of_isEmpty`,
  `LinearMap.isSeparated_one_iff_linearIndependent`, `LinearMap.IsSeparated.linearIndependent`:
  separated linear-form families and linear independence.
* `Finset.cubeDensity`, `Finset.cubeDensity_def`, `Finset.cubeDensity_eq_uniformOn_real`,
  `Finset.isProbabilityMeasure_uniformOn_cube`, `Finset.cubeDensity_and_eq_mul`,
  `Finset.cubeDensity_forall_mem_eq_prod`, `Finset.cubeDensity_forall_eq_prod`,
  `Finset.cubeDensity_eq_sum_filter`, `Finset.cubeDensity_forall_mem_eq`:
  discrete cube density, product factorization, partition summation, and coordinate slices.

## References

* Thomas Karam, *On small densities defined without pseudorandomness*, arXiv:2405.04391 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Function
open scoped BigOperators

/-! ### Coordinate Support of Linear Forms over `ZMod p` -/

namespace LinearMap

section Support

variable {p n : ℕ}

/-- The coordinate support of a `ZMod p`-linear form `φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p`,
consisting of those indices `i : Fin n` on which `φ (Pi.single i 1) ≠ 0`. -/
def zmodSupport (φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ φ (Pi.single i 1) ≠ 0

/-- Definitional unfolding of `LinearMap.zmodSupport`. -/
theorem zmodSupport_def (φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    φ.zmodSupport = Finset.univ.filter fun i ↦ φ (Pi.single i 1) ≠ 0 := by rfl

/-- Membership characterization for `LinearMap.zmodSupport`. -/
@[simp, grind =]
theorem mem_zmodSupport_iff (φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (i : Fin n) :
    i ∈ φ.zmodSupport ↔ φ (Pi.single i 1) ≠ 0 := by
  simp [zmodSupport_def]

/-- Expansion of a `ZMod p`-linear form in the standard basis `Pi.single i 1`. -/
theorem linearForm_apply_eq_sum (φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
    (x : Fin n → ZMod p) :
    φ x = ∑ i : Fin n, x i * φ (Pi.single i 1) := by
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod p) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    φ x = φ (∑ i : Fin n, x i • Pi.single i (1 : ZMod p)) := by rw [← hx]
    _ = ∑ i : Fin n, x i * φ (Pi.single i 1) := by
      simp [map_sum, map_smul, smul_eq_mul]

/-- Expansion of a `ZMod p`-linear form over its coordinate support `φ.zmodSupport`. -/
theorem linearForm_apply_eq_sum_zmodSupport (φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
    (x : Fin n → ZMod p) :
    φ x = ∑ i ∈ φ.zmodSupport, x i * φ (Pi.single i 1) := by
  rw [linearForm_apply_eq_sum]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  have hzero : φ (Pi.single i 1) = 0 := not_ne_iff.mp ((mem_zmodSupport_iff φ i).not.mp hi)
  simp [hzero]

/-- Two inputs agreeing on `φ.zmodSupport` have the same value under `φ`. -/
theorem eq_of_eqOn_zmodSupport (φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
    {x y : Fin n → ZMod p} (h : Set.EqOn x y φ.zmodSupport) :
    φ x = φ y := by
  rw [linearForm_apply_eq_sum_zmodSupport, linearForm_apply_eq_sum_zmodSupport]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [h hi]

/-- The zero linear form has empty coordinate support. -/
@[simp]
theorem zmodSupport_zero :
    (0 : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p).zmodSupport = ∅ := by
  ext i
  simp

/-- Negating a linear form preserves its coordinate support. -/
@[simp]
theorem zmodSupport_neg (φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    (-φ).zmodSupport = φ.zmodSupport := by
  ext i
  simp

/-- The support of a sum of two linear forms is contained in the union of their supports. -/
theorem zmodSupport_add_subset (φ ψ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    (φ + ψ).zmodSupport ⊆ φ.zmodSupport ∪ ψ.zmodSupport := by
  intro i hi
  simp only [mem_zmodSupport_iff, Finset.mem_union] at hi ⊢
  by_contra h
  push Not at h
  exact hi (by simp [h.1, h.2])

/-- Subadditivity of coordinate support cardinality under addition of linear forms. -/
theorem card_zmodSupport_add_le (φ ψ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    (φ + ψ).zmodSupport.card ≤ φ.zmodSupport.card + ψ.zmodSupport.card :=
  (Finset.card_le_card (zmodSupport_add_subset φ ψ)).trans (Finset.card_union_le _ _)

/-- The support of a difference of two linear forms is contained in the union of their supports. -/
theorem zmodSupport_sub_subset (φ ψ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    (φ - ψ).zmodSupport ⊆ φ.zmodSupport ∪ ψ.zmodSupport := by
  rw [sub_eq_add_neg]
  simpa using zmodSupport_add_subset φ (-ψ)

/-- Subadditivity of coordinate support cardinality under subtraction of linear forms. -/
theorem card_zmodSupport_sub_le (φ ψ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    (φ - ψ).zmodSupport.card ≤ φ.zmodSupport.card + ψ.zmodSupport.card := by
  rw [sub_eq_add_neg]
  simpa using card_zmodSupport_add_le φ (-ψ)

/-- The support of a finite sum of linear forms is contained in the union of their supports. -/
theorem zmodSupport_sum_subset {ι : Type*} (s : Finset ι)
    (φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    (∑ j ∈ s, φ j).zmodSupport ⊆ s.biUnion fun j ↦ (φ j).zmodSupport := by
  intro i hi
  simp only [mem_zmodSupport_iff, Finset.mem_biUnion] at hi ⊢
  by_contra h
  push Not at h
  exact hi (by rw [LinearMap.sum_apply]; exact Finset.sum_eq_zero fun j hj ↦ h j hj)

/-- Scaling by a nonzero scalar in a prime field `ZMod p` preserves coordinate support. -/
@[simp]
theorem zmodSupport_smul [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0)
    (φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    (c • φ).zmodSupport = φ.zmodSupport := by
  ext i
  simp [smul_eq_mul, hc]

/-- When `1 < p`, the `i`-th coordinate projection has support `{i}`. -/
theorem zmodSupport_proj_of_one_lt (hp : 1 < p) (i : Fin n) :
    (LinearMap.proj (R := ZMod p) (φ := fun _ : Fin n ↦ ZMod p) i).zmodSupport = {i} := by
  have : Fact (1 < p) := ⟨hp⟩
  ext j
  simp only [mem_zmodSupport_iff, proj_apply, Pi.single_apply, Finset.mem_singleton]
  split_ifs with h
  · simp [h.symm]
  · simp [Ne.symm h]

/-- Over a prime field `ZMod p`, the `i`-th coordinate projection has support `{i}`. -/
@[simp]
theorem zmodSupport_proj [Fact p.Prime] (i : Fin n) :
    (LinearMap.proj (R := ZMod p) (φ := fun _ : Fin n ↦ ZMod p) i).zmodSupport = {i} :=
  zmodSupport_proj_of_one_lt (Fact.out : p.Prime).one_lt i

/-- A linear form has empty coordinate support if and only if it is the zero linear form. -/
@[simp]
theorem zmodSupport_eq_empty_iff (φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    φ.zmodSupport = ∅ ↔ φ = 0 := by
  constructor
  · intro h
    refine LinearMap.ext fun x ↦ ?_
    rw [linearForm_apply_eq_sum_zmodSupport, h]
    simp
  · rintro rfl
    exact zmodSupport_zero

end Support

/-! ### Separated Families of Linear Forms -/

section Separated

variable {p n : ℕ} {ι : Type*} [Fintype ι]

/-- A finite family `φ` of `ZMod p`-linear forms is `r`-separated if every nontrivial linear
combination `∑ i, a i • φ i` has coordinate support of cardinality at least `r`. -/
def IsSeparated (r : ℕ) (φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) : Prop :=
  ∀ a : ι → ZMod p, a ≠ 0 → r ≤ (∑ i, a i • φ i).zmodSupport.card

/-- Definitional unfolding of `LinearMap.IsSeparated`. -/
theorem isSeparated_def (r : ℕ) (φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    IsSeparated r φ =
      (∀ a : ι → ZMod p, a ≠ 0 → r ≤ (∑ i, a i • φ i).zmodSupport.card) := by rfl

/-- Characterization of `LinearMap.IsSeparated`. -/
theorem isSeparated_iff (r : ℕ) (φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    IsSeparated r φ ↔
      ∀ a : ι → ZMod p, a ≠ 0 → r ≤ (∑ i, a i • φ i).zmodSupport.card := Iff.rfl

/-- Monotonicity of separation in the lower bound `r`. -/
theorem IsSeparated.mono {r r' : ℕ} {φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (h : IsSeparated r φ) (hrr' : r' ≤ r) : IsSeparated r' φ :=
  fun a ha ↦ hrr'.trans (h a ha)

/-- Precomposing a separated family with an injective reindexing preserves separation. -/
theorem IsSeparated.comp_injective {ι' : Type*} [Fintype ι'] {r : ℕ}
    {φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p} (h : IsSeparated r φ)
    {f : ι' → ι} (hf : Function.Injective f) :
    IsSeparated r (φ ∘ f) := by
  classical
  intro a' ha'
  let a : ι → ZMod p := Function.extend f a' (0 : ι → ZMod p)
  have ha : a ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j : ι', a' j ≠ 0 := by
      by_contra h0
      push Not at h0
      exact ha' (funext h0)
    intro ha0
    have hfj : a (f j) = 0 := congrFun ha0 (f j)
    rw [show a (f j) = a' j from hf.extend_apply a' (0 : ι → ZMod p) j] at hfj
    exact hj hfj
  have hsum : (∑ i : ι, a i • φ i) = ∑ j : ι', a' j • φ (f j) := by
    calc
      (∑ i : ι, a i • φ i)
          = ∑ i ∈ Finset.univ.image f, a i • φ i := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
              have hnot : ¬ ∃ j : ι', f j = i := by simpa [Finset.mem_image] using hi
              simp [a, hnot]
      _ = ∑ j : ι', a (f j) • φ (f j) := Finset.sum_image fun j₁ _ j₂ _ h12 ↦ hf h12
      _ = ∑ j : ι', a' j • φ (f j) := Finset.sum_congr rfl fun j _ ↦ by
              rw [show a (f j) = a' j from hf.extend_apply a' (0 : ι → ZMod p) j]
  simpa [Function.comp_apply, ← hsum] using h a ha

/-- Every family of linear forms is `0`-separated. -/
@[simp]
theorem isSeparated_zero (φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    IsSeparated 0 φ :=
  fun _ _ ↦ Nat.zero_le _

/-- Every empty family of linear forms is `r`-separated for any `r`. -/
theorem isSeparated_of_isEmpty [IsEmpty ι] (r : ℕ)
    (φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    IsSeparated r φ :=
  fun a ha ↦ (ha (Subsingleton.elim a 0)).elim

/-- A finite family of `ZMod p`-linear forms is `1`-separated if and only if it is linearly
independent over `ZMod p`. -/
theorem isSeparated_one_iff_linearIndependent (φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    IsSeparated 1 φ ↔ LinearIndependent (ZMod p) φ := by
  rw [isSeparated_iff, Fintype.linearIndependent_iff]
  constructor
  · intro h a ha0 i
    by_contra hai
    have ha : a ≠ 0 := fun h0 ↦ hai (congrFun h0 i)
    have hcard : 1 ≤ (∑ j, a j • φ j).zmodSupport.card := h a ha
    rw [ha0, zmodSupport_zero, Finset.card_empty] at hcard
    omega
  · intro h a ha
    have hne : (∑ i, a i • φ i) ≠ 0 := fun h0 ↦ ha (funext (h a h0))
    exact Finset.card_pos.mpr
      (Finset.ne_empty_iff_nonempty.mp ((zmodSupport_eq_empty_iff _).not.mpr hne))

/-- Every `r`-separated finite family of `ZMod p`-linear forms with `1 ≤ r` is linearly
independent over `ZMod p`. -/
theorem IsSeparated.linearIndependent {r : ℕ} (hr : 1 ≤ r)
    {φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p} (h : IsSeparated r φ) :
    LinearIndependent (ZMod p) φ :=
  (isSeparated_one_iff_linearIndependent φ).mp (h.mono hr)

end Separated

end LinearMap

/-! ### Cube Density and Disjoint-Coordinate Factorization -/

namespace Finset

section CubeDensity

/-- The normalized density of points in the discrete cube `S ^ n` satisfying `P`, equal to
`#((Fintype.piFinset fun _ : Fin n ↦ S).filter P) / S.card ^ n` (totalized to `0` when
`S = ∅` and `n ≥ 1`). -/
noncomputable def cubeDensity {α : Type*} {n : ℕ} (S : Finset α)
    (P : (Fin n → α) → Prop) : ℝ := by
  classical
  exact (#((Fintype.piFinset fun _ : Fin n ↦ S).filter P) : ℝ) / (S.card : ℝ) ^ n

/-- Definitional unfolding of `Finset.cubeDensity`. -/
theorem cubeDensity_def {α : Type*} {n : ℕ} (S : Finset α) (P : (Fin n → α) → Prop)
    [DecidablePred P] :
    cubeDensity S P =
      (#((Fintype.piFinset fun _ : Fin n ↦ S).filter P) : ℝ) / (S.card : ℝ) ^ n := by
  classical
  simp only [cubeDensity]
  congr 1
  norm_cast
  exact congrArg Finset.card (Finset.filter_congr_decidable _ P (Classical.decPred P))

/-- Cube density is always nonnegative. -/
theorem cubeDensity_nonneg {α : Type*} {n : ℕ} (S : Finset α) (P : (Fin n → α) → Prop) :
    0 ≤ cubeDensity S P := by
  classical
  rw [cubeDensity_def]
  positivity

/-- Cube density is always at most `1`. -/
theorem cubeDensity_le_one {α : Type*} {n : ℕ} (S : Finset α) (P : (Fin n → α) → Prop) :
    cubeDensity S P ≤ 1 := by
  classical
  rw [cubeDensity_def]
  refine div_le_one_of_le₀ ?_ (by positivity)
  have hle : #((Fintype.piFinset fun _ : Fin n ↦ S).filter P) ≤
      #(Fintype.piFinset fun _ : Fin n ↦ S) := Finset.card_filter_le _ _
  rw [Fintype.card_piFinset_const] at hle
  exact_mod_cast hle

/-- Monotonicity of `Finset.cubeDensity` under pointwise implication on `S ^ n`. -/
theorem cubeDensity_mono {α : Type*} {n : ℕ} {S : Finset α}
    {P Q : (Fin n → α) → Prop}
    (h : ∀ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S), P x → Q x) :
    cubeDensity S P ≤ cubeDensity S Q := by
  classical
  rw [cubeDensity_def, cubeDensity_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card fun x hx ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
      h x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2⟩

/-- Congruence of `Finset.cubeDensity` under pointwise equivalence on `S ^ n`. -/
theorem cubeDensity_congr {α : Type*} {n : ℕ} {S : Finset α}
    {P Q : (Fin n → α) → Prop}
    (h : ∀ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S), P x ↔ Q x) :
    cubeDensity S P = cubeDensity S Q :=
  le_antisymm
    (cubeDensity_mono fun x hx hp ↦ (h x hx).mp hp)
    (cubeDensity_mono fun x hx hq ↦ (h x hx).mpr hq)

/-- Characterization of `cubeDensity S P = 0`. -/
theorem cubeDensity_eq_zero_iff {α : Type*} {n : ℕ} (S : Finset α)
    (P : (Fin n → α) → Prop) :
    cubeDensity S P = 0 ↔ ∀ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S), ¬ P x := by
  classical
  rw [cubeDensity_def]
  by_cases hden : (S.card : ℝ) ^ n = 0
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp <| by
      by_contra hc
      exact pow_ne_zero n (Nat.cast_ne_zero.mpr hc) hden
    have hn0 : n ≠ 0 := by rintro rfl; simp at hden
    have hpi : Fintype.piFinset (fun _ : Fin n ↦ S) = ∅ := by
      rw [hS0, Fintype.piFinset_eq_empty]
      exact ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, rfl⟩
    simp [hden, hpi]
  · rw [div_eq_zero_iff, or_iff_left hden, Nat.cast_eq_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]

/-- Characterization of `cubeDensity S P = 1` when `S` is nonempty. -/
theorem cubeDensity_eq_one_iff {α : Type*} {n : ℕ} {S : Finset α} (hs : S.Nonempty)
    (P : (Fin n → α) → Prop) :
    cubeDensity S P = 1 ↔ ∀ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S), P x := by
  classical
  rw [cubeDensity_def]
  have hden : (S.card : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hs.card_pos.ne')
  rw [div_eq_one_iff_eq hden]
  norm_cast
  rw [← Fintype.card_piFinset_const S n]
  constructor
  · intro hcard x hx
    have heq : (Fintype.piFinset fun _ : Fin n ↦ S).filter P =
        Fintype.piFinset fun _ : Fin n ↦ S :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
    exact (Finset.mem_filter.mp (heq ▸ hx)).2
  · intro hforall
    rw [Finset.filter_true_of_mem hforall]

/-- The density of `fun _ ↦ False` is `0`. -/
@[simp]
theorem cubeDensity_false {α : Type*} {n : ℕ} (S : Finset α) :
    cubeDensity (n := n) S (fun _ ↦ False) = 0 := by
  rw [cubeDensity_eq_zero_iff]
  intro _ _ h
  exact h

/-- For nonempty `S`, the density of `fun _ ↦ True` is `1`. -/
@[simp]
theorem cubeDensity_true {α : Type*} {n : ℕ} {S : Finset α} (hs : S.Nonempty) :
    cubeDensity (n := n) S (fun _ ↦ True) = 1 := by
  rw [cubeDensity_eq_one_iff hs]
  intro _ _
  trivial

/-- Complement law for `Finset.cubeDensity` when `S` is nonempty. -/
theorem cubeDensity_complement {α : Type*} {n : ℕ} {S : Finset α} (hs : S.Nonempty)
    (P : (Fin n → α) → Prop) :
    cubeDensity S (fun x ↦ ¬ P x) = 1 - cubeDensity S P := by
  classical
  rw [cubeDensity_def, cubeDensity_def]
  have hden : (S.card : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hs.card_pos.ne')
  have haddR : (((Fintype.piFinset fun _ : Fin n ↦ S).filter P).card : ℝ) +
      (((Fintype.piFinset fun _ : Fin n ↦ S).filter fun x ↦ ¬ P x).card : ℝ) =
      (S.card : ℝ) ^ n := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not P).trans
      (Fintype.card_piFinset_const S n)
  rw [eq_sub_iff_add_eq, add_comm, ← add_div, haddR, div_self hden]

/-- Bridge between `Finset.cubeDensity` and the real mass under `ProbabilityTheory.uniformOn`
on the product finset `S ^ n`. -/
theorem cubeDensity_eq_uniformOn_real {α : Type*} {n : ℕ} [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Finset α) (P : (Fin n → α) → Prop) :
    cubeDensity S P =
      (ProbabilityTheory.uniformOn
        (Set.pi Set.univ fun _ : Fin n ↦ (S : Set α))).real {x | P x} := by
  classical
  let C : Finset (Fin n → α) := Fintype.piFinset fun _ : Fin n ↦ S
  have hcoe : (C : Set (Fin n → α)) = Set.pi Set.univ fun _ : Fin n ↦ (S : Set α) :=
    Fintype.coe_piFinset _
  have hinter : (C : Set (Fin n → α)) ∩ {x | P x} = (C.filter P : Set (Fin n → α)) := by
    ext x
    simp
  rw [← hcoe, MeasureTheory.measureReal_def,
    ← ProbabilityTheory.uniformOn_inter_self C.finite_toSet, hinter,
    Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    MeasureTheory.Measure.uniformOfFinset_apply, ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast, Finset.mem_coe, Finset.filter_mem_eq_inter,
    Finset.inter_filter, Finset.inter_self, C]
  rw [Finset.filter_congr_decidable _ P (Classical.decPred P),
    Fintype.card_piFinset_const, Nat.cast_pow, cubeDensity_def]

/-- When `S` is nonempty, the uniform counting measure on `S ^ n` is a probability measure. -/
theorem isProbabilityMeasure_uniformOn_cube {α : Type*} {n : ℕ} [MeasurableSpace α]
    [MeasurableSingletonClass α] {S : Finset α} (hs : S.Nonempty) :
    MeasureTheory.IsProbabilityMeasure
      (ProbabilityTheory.uniformOn (Set.pi Set.univ fun _ : Fin n ↦ (S : Set α))) := by
  classical
  rw [← Fintype.coe_piFinset (fun _ : Fin n ↦ S)]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn
    (Finset.finite_toSet _) (hs.piFinset_const)

private def swapCoords {α : Type*} {n : ℕ} (A : Finset (Fin n)) (x y : Fin n → α) :
    Fin n → α :=
  fun k ↦ if k ∈ A then x k else y k

private lemma swapCoords_mem {α : Type*} {n : ℕ} {S : Finset α}
    (A : Finset (Fin n)) {x y : Fin n → α}
    (hx : x ∈ Fintype.piFinset (fun _ : Fin n ↦ S))
    (hy : y ∈ Fintype.piFinset (fun _ : Fin n ↦ S)) :
    swapCoords A x y ∈ Fintype.piFinset (fun _ : Fin n ↦ S) := by
  rw [Fintype.mem_piFinset] at hx hy ⊢
  intro k
  dsimp [swapCoords]
  split_ifs <;> [exact hx k; exact hy k]

private lemma swapCoords_involutive {α : Type*} {n : ℕ} (A : Finset (Fin n))
    (x y : Fin n → α) :
    swapCoords A (swapCoords A x y) (swapCoords A y x) = x := by
  ext k; dsimp [swapCoords]; by_cases hk : k ∈ A <;> simp [hk]

/-- Binary disjoint-coordinate product factorization for `Finset.cubeDensity`. -/
theorem cubeDensity_and_eq_mul {α : Type*} {n : ℕ} (S : Finset α)
    {A B : Finset (Fin n)} (hAB : Disjoint A B) {P Q : (Fin n → α) → Prop}
    (hP : ∀ x y : Fin n → α, (∀ k ∈ A, x k = y k) → (P x ↔ P y))
    (hQ : ∀ x y : Fin n → α, (∀ k ∈ B, x k = y k) → (Q x ↔ Q y)) :
    cubeDensity S (fun x ↦ P x ∧ Q x) = cubeDensity S P * cubeDensity S Q := by
  classical
  let C : Finset (Fin n → α) := Fintype.piFinset fun _ : Fin n ↦ S
  have hL : ∀ u v : Fin n → α, ∀ k ∈ A, swapCoords A u v k = u k :=
    fun _ _ k hk ↦ by simp [swapCoords, hk]
  have hR : ∀ u v : Fin n → α, ∀ k ∈ B, swapCoords A u v k = v k :=
    fun _ _ k hk ↦ by simp [swapCoords, Finset.disjoint_right.mp hAB hk]
  have hcard : #(C.filter P) * #(C.filter Q) = #(C.filter fun x ↦ P x ∧ Q x) * #C := by
    rw [← Finset.card_product, ← Finset.card_product]
    refine Finset.card_bij (fun p _ ↦ (swapCoords A p.1 p.2, swapCoords A p.2 p.1)) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
      rcases hp with ⟨⟨hxC, hxP⟩, ⟨hyC, hyQ⟩⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨swapCoords_mem A hxC hyC,
        (hP _ _ (hL x y)).mpr hxP, (hQ _ _ (hR x y)).mpr hyQ⟩, swapCoords_mem A hyC hxC⟩
    · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      ext k <;>
        [have hk1 := congrFun h1 k; have hk2 := congrFun h1 k] <;>
        [have hk2 := congrFun h2 k; have hk1 := congrFun h2 k] <;>
        · dsimp [swapCoords] at *; by_cases hk : k ∈ A <;> simp_all
    · rintro ⟨u, v⟩ huv
      rw [Finset.mem_product, Finset.mem_filter] at huv
      rcases huv with ⟨⟨huC, huP, huQ⟩, hvC⟩
      refine ⟨(swapCoords A u v, swapCoords A v u), Finset.mem_product.mpr ⟨?_, ?_⟩,
        Prod.ext (swapCoords_involutive A u v) (swapCoords_involutive A v u)⟩
      · exact Finset.mem_filter.mpr ⟨swapCoords_mem A huC hvC, (hP _ _ (hL u v)).mpr huP⟩
      · exact Finset.mem_filter.mpr ⟨swapCoords_mem A hvC huC, (hQ _ _ (hR v u)).mpr huQ⟩
  rw [cubeDensity_def, cubeDensity_def, cubeDensity_def]
  have hden : (#C : ℝ) = (S.card : ℝ) ^ n := by
    dsimp [C]; rw [Fintype.card_piFinset_const, Nat.cast_pow]
  by_cases hd0 : (S.card : ℝ) ^ n = 0
  · simp [hd0]
  · have hcardR : (#(C.filter P) : ℝ) * (#(C.filter Q) : ℝ) =
        (#(C.filter fun x ↦ P x ∧ Q x) : ℝ) * (S.card : ℝ) ^ n := by
      rw [← hden]; exact_mod_cast hcard
    field_simp [hd0]
    exact hcardR.symm

/-- Disjoint-coordinate product factorization of `Finset.cubeDensity` over a `Finset` of
predicates. -/
theorem cubeDensity_forall_mem_eq_prod {α ι : Type*} {n : ℕ} {S : Finset α}
    (hs : S.Nonempty) (I : Finset ι) (T : ι → Finset (Fin n))
    (hT : (I : Set ι).Pairwise (Disjoint on T)) (P : ι → (Fin n → α) → Prop)
    (hP : ∀ i ∈ I, ∀ x y : Fin n → α, (∀ k ∈ T i, x k = y k) → (P i x ↔ P i y)) :
    cubeDensity S (fun x ↦ ∀ i ∈ I, P i x) = ∏ i ∈ I, cubeDensity S (P i) := by
  classical
  induction I using Finset.induction with
  | empty => simpa using cubeDensity_true (n := n) hs
  | @insert a J ha ih =>
    have hT_J : (J : Set ι).Pairwise (Disjoint on T) :=
      hT.mono (Finset.coe_subset.mpr (Finset.subset_insert a J))
    have hP_J : ∀ i ∈ J, ∀ x y : Fin n → α, (∀ k ∈ T i, x k = y k) → (P i x ↔ P i y) :=
      fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)
    have hdisj : Disjoint (T a) (J.biUnion T) := Finset.disjoint_left.mpr fun k hkA hkU ↦ by
      obtain ⟨j, hj, hkT⟩ := Finset.mem_biUnion.mp hkU
      have hne : a ≠ j := fun h ↦ ha (h ▸ hj)
      exact Finset.disjoint_left.mp
        (hT (Finset.mem_insert_self a J) (Finset.mem_insert_of_mem hj) hne) hkA hkT
    have hdep_J : ∀ x y : Fin n → α, (∀ k ∈ J.biUnion T, x k = y k) →
        ((∀ i ∈ J, P i x) ↔ (∀ i ∈ J, P i y)) := fun x y hxy ↦
      forall₂_congr fun i hi ↦ hP_J i hi x y fun k hk ↦
        hxy k (Finset.mem_biUnion.mpr ⟨i, hi, hk⟩)
    rw [cubeDensity_congr (Q := fun x ↦ P a x ∧ ∀ i ∈ J, P i x)
      (fun x _ ↦ Finset.forall_mem_insert _ _ _),
      cubeDensity_and_eq_mul S hdisj (hP a (Finset.mem_insert_self a J)) hdep_J,
      ih hT_J hP_J, Finset.prod_insert ha]

/-- Disjoint-coordinate product factorization of `Finset.cubeDensity` over a finite index type. -/
theorem cubeDensity_forall_eq_prod {α ι : Type*} [Fintype ι] {n : ℕ} {S : Finset α}
    (hs : S.Nonempty) (T : ι → Finset (Fin n)) (hT : Pairwise (Disjoint on T))
    (P : ι → (Fin n → α) → Prop)
    (hP : ∀ i, ∀ x y : Fin n → α, (∀ k ∈ T i, x k = y k) → (P i x ↔ P i y)) :
    cubeDensity S (fun x ↦ ∀ i, P i x) = ∏ i : ι, cubeDensity S (P i) := by
  simpa using cubeDensity_forall_mem_eq_prod hs (Finset.univ : Finset ι) T
    (fun i _ j _ hij ↦ hT hij) P (fun i _ ↦ hP i)

/-- Law of total probability for `Finset.cubeDensity` over a finite partition. -/
theorem cubeDensity_eq_sum_filter {α β : Type*} {n : ℕ} [Fintype β] (S : Finset α)
    (P : (Fin n → α) → Prop) (f : (Fin n → α) → β) :
    cubeDensity S P = ∑ y : β, cubeDensity S (fun x ↦ P x ∧ f x = y) := by
  classical
  let C : Finset (Fin n → α) := Fintype.piFinset fun _ : Fin n ↦ S
  have hpart : #(C.filter P) = ∑ y : β, #(C.filter fun x ↦ P x ∧ f x = y) := by
    calc
      #(C.filter P)
          = ∑ y ∈ (Finset.univ : Finset β), #{x ∈ C.filter P | f x = y} :=
              Finset.card_eq_sum_card_fiberwise fun x _ ↦ Finset.mem_univ (f x)
      _ = ∑ y : β, #(C.filter fun x ↦ P x ∧ f x = y) :=
              Finset.sum_congr rfl fun y _ ↦ by rw [Finset.filter_filter]
  rw [cubeDensity_def]
  simp_rw [cubeDensity_def, ← Finset.sum_div]
  congr 1
  exact_mod_cast hpart

/-- The density on `S ^ n` of points whose coordinates on `J` match `c` equals
`(S.card : ℝ) ^ (-(J.card : ℤ))` whenever `S` is nonempty and `c` maps `J` into `S`. -/
theorem cubeDensity_forall_mem_eq {α : Type*} {n : ℕ} {S : Finset α} (hs : S.Nonempty)
    (J : Finset (Fin n)) (c : Fin n → α) (hc : ∀ j ∈ J, c j ∈ S) :
    cubeDensity S (fun x ↦ ∀ j ∈ J, x j = c j) = (S.card : ℝ) ^ (-(J.card : ℤ)) := by
  classical
  rw [cubeDensity_def]
  let T : Fin n → Finset α := fun j ↦ if j ∈ J then {c j} else S
  have hfilter : (Fintype.piFinset fun _ : Fin n ↦ S).filter (fun x ↦ ∀ j ∈ J, x j = c j) =
      Fintype.piFinset T := by
    ext x
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun ⟨hxS, hxJ⟩ j ↦ ?_, fun hxT ↦ ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩⟩
    · dsimp [T]
      split_ifs with hj <;> [exact Finset.mem_singleton.mpr (hxJ j hj); exact hxS j]
    · have hjT := hxT j
      dsimp [T] at hjT
      split_ifs at hjT with hj <;> [exact (Finset.mem_singleton.mp hjT) ▸ hc j hj; exact hjT]
    · have hjT := hxT j
      dsimp [T] at hjT
      rwa [ite_eq_left hj, Finset.mem_singleton] at hjT
  have hprod : ∏ j : Fin n, (T j).card = S.card ^ (n - J.card) := by
    rw [show (Finset.univ : Finset (Fin n)) = J ∪ (Finset.univ \ J) from by ext j; simp,
      Finset.prod_union disjoint_sdiff_self_right,
      Finset.prod_eq_one (fun j hj ↦ by dsimp [T]; simp [hj]), one_mul]
    calc
      ∏ j ∈ (Finset.univ \ J), (T j).card = ∏ _j ∈ (Finset.univ \ J), S.card :=
          Finset.prod_congr rfl fun j hj ↦ by dsimp [T]; simp [(Finset.mem_sdiff.mp hj).2]
      _ = S.card ^ (n - J.card) := by
          rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin]
  rw [hfilter, Fintype.card_piFinset, hprod, Nat.cast_pow, zpow_neg, zpow_natCast]
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hs.card_pos
  have hJn : J.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ J
  field_simp [hcard_pos.ne']
  rw [← pow_add, Nat.sub_add_cancel hJn]

end CubeDensity

end Finset
