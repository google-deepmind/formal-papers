module

public import PaperLib.Computability.AutomaticSequence.Decimation
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import PaperLib.Computability.RegularSequence.Closure
public import Mathlib.RingTheory.PowerSeries.Basic

import PaperLib.Computability.AutomaticSequence.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.RingTheory.PowerSeries.Cartier

/-!
# Finite-Range Equivalence, Affine Decimations, and Cauchy Convolution for Regular Sequences

This module extends `PaperLib.Computability.RegularSequence.Basic` and
`PaperLib.Computability.RegularSequence.Closure` with:

- **Finite-range automaticity equivalence**: for `2 ≤ k`, a `(ℤ, k)`-regular sequence with finite
  range (in particular, valued in a finite additive commutative group) is `k`-automatic
  (`PaperLib.Computability.IsKRegular.isAutomatic_of_finite_range`,
  `PaperLib.Computability.isKRegular_iff_isAutomatic_of_finite_range`,
  `PaperLib.Computability.IsKRegular.isAutomatic_of_finite_target`).
- **Homomorphisms, pointwise products, and affine decimations**: post-composition with `M →ₗ[R] N`
  or `M →+ N` (`PaperLib.Computability.IsKRegular.comp_linearMap`,
  `PaperLib.Computability.IsKRegular.comp_hom`), pointwise scalar/ring multiplication
  (`PaperLib.Computability.IsKRegular.const_smul`,
  `PaperLib.Computability.IsKRegular.pointwise_smul`,
  `PaperLib.Computability.IsKRegular.mul_int`), and closure under arbitrary affine decimations
  `n ↦ s (m * n + c)` (`PaperLib.Computability.IsKRegular.comp_mul_add_of_isNoetherianRing`,
  `PaperLib.Computability.IsKRegular.comp_mul_left`,
  `PaperLib.Computability.IsKRegular.comp_mul_right`).
- **Cauchy convolution closure via Cartier operators**: over any commutative ring `A` and any
  nonzero radix `k`, `(ℤ, k)`-regular sequences are closed under `TauCeti.cauchyConv`, finite
  `Finset`-indexed Cauchy products, and iterated Cauchy powers
  (`PaperLib.Computability.IsKRegular.cauchyConv`,
  `PaperLib.Computability.IsKRegular.finsetProd_cauchyConv`,
  `PaperLib.Computability.IsKRegular.cauchyPow`).
- **Separating witnesses**: `PaperLib.Computability.isKRegular_two_id_sub_thueMorseSign` and
  `PaperLib.Computability.isKRegular_cauchyConv_const_one_int`.

## Main results

- `PaperLib.Computability.IsKRegular.isAutomatic_of_finite_range`,
  `PaperLib.Computability.isKRegular_iff_isAutomatic_of_finite_range`,
  `PaperLib.Computability.IsKRegular.isAutomatic_of_finite_target`
- `PaperLib.Computability.IsKRegular.comp_linearMap`,
  `PaperLib.Computability.IsKRegular.comp_hom`,
  `PaperLib.Computability.IsKRegular.const_smul`,
  `PaperLib.Computability.IsKRegular.pointwise_smul`,
  `PaperLib.Computability.IsKRegular.mul_int`
- `PaperLib.Computability.IsKRegular.comp_mul_add_of_isNoetherianRing`,
  `PaperLib.Computability.IsKRegular.comp_mul_left`,
  `PaperLib.Computability.IsKRegular.comp_mul_right`
- `PaperLib.Computability.IsKRegular.cauchyConv`,
  `PaperLib.Computability.IsKRegular.finsetProd_cauchyConv`,
  `PaperLib.Computability.IsKRegular.cauchyPow`
- `PaperLib.Computability.isKRegular_two_id_sub_thueMorseSign`,
  `PaperLib.Computability.isKRegular_cauchyConv_const_one_int`

## References

- J.-P. Allouche and J. Shallit, *The ring of $k$-regular sequences*, Theoretical Computer Science
  **98** (1992), 163–197, `doi:10.1016/0304-3975(92)90001-v`.
- J.-P. Allouche and J. Shallit, *The ring of $k$-regular sequences, II*, Theoretical Computer
  Science (2003), `doi:10.1016/s0304-3975(03)00090-2`.
- P.-G. Becker, *$k$-Regular Power Series and Mahler-Type Functional Equations*, Journal of Number
  Theory **49** (1994), 269–286, `doi:10.1006/jnth.1994.1093`.
- J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press, Cambridge, 2003, Chapter 16, `doi:10.1017/cbo9780511546563`,
  ISBN 978-0-521-82332-6.
* Bartosz Sobolewski, Maciej Ulas, *Values of binary partition function represented by a sum of
  three squares*, arXiv:2211.16622 (2022) (source licensed under CC BY 4.0).

## Tags

k-regular sequence, automatic sequence, finite range, Cauchy convolution, Cartier operator,
Allouche-Shallit
-/

public section

namespace PaperLib.Computability

open TauCeti
open scoped PowerSeries

/-! ### Finite-range equivalence with `k`-automaticity -/

section FiniteRange

variable {k : ℕ} {M : Type*} [AddCommGroup M] {a : ℕ → M}

private lemma exists_finset_subset_mem_span_int {A : Set (ℕ → M)} {x : ℕ → M}
    (hx : x ∈ Submodule.span ℤ A) :
    ∃ S : Finset (ℕ → M), (S : Set (ℕ → M)) ⊆ A ∧ x ∈ Submodule.span ℤ (S : Set (ℕ → M)) := by
  classical
  induction hx using Submodule.span_induction with
  | mem y hy =>
    refine ⟨{y}, ?_, Submodule.subset_span (Finset.mem_singleton_self y)⟩
    simpa [Set.singleton_subset_iff] using hy
  | zero => exact ⟨∅, by simp, Submodule.zero_mem _⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨Sx, hSxA, hxS⟩ := ihx
    obtain ⟨Sy, hSyA, hyS⟩ := ihy
    refine ⟨Sx ∪ Sy, ?_, Submodule.add_mem _ ?_ ?_⟩
    · simp only [Finset.coe_union, Set.union_subset_iff]
      exact ⟨hSxA, hSyA⟩
    · exact Submodule.span_mono (by simp) hxS
    · exact Submodule.span_mono (by simp) hyS
  | smul c x _ ihx =>
    obtain ⟨Sx, hSxA, hxS⟩ := ihx
    exact ⟨Sx, hSxA, Submodule.smul_mem _ c hxS⟩

private lemma isKRegular_int_iff_exists_finset_subset_kernel_span :
    IsKRegular ℤ k a ↔
      ∃ S : Finset (ℕ → M),
        (S : Set (ℕ → M)) ⊆ kernel k a ∧
          Submodule.span ℤ (S : Set (ℕ → M)) = Submodule.span ℤ (kernel k a) := by
  classical
  constructor
  · intro ha
    rw [isKRegular_def] at ha
    obtain ⟨T, hT⟩ := ha
    suffices h : ∀ U : Finset (ℕ → M),
        (∀ t ∈ U, t ∈ Submodule.span ℤ (kernel k a)) →
        ∃ S : Finset (ℕ → M),
          (S : Set (ℕ → M)) ⊆ kernel k a ∧ (U : Set (ℕ → M)) ⊆ Submodule.span ℤ (S : Set (ℕ → M)) by
      have hTmem : ∀ t ∈ T, t ∈ Submodule.span ℤ (kernel k a) := fun t ht ↦ by
        rw [← hT]
        exact Submodule.subset_span ht
      obtain ⟨S, hSk, hTS⟩ := h T hTmem
      refine ⟨S, hSk, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
      · exact hSk.trans Submodule.subset_span
      · rw [← hT]
        exact Submodule.span_le.mpr hTS
    intro U
    induction U using Finset.induction with
    | empty =>
      intro _
      exact ⟨∅, by simp, by simp⟩
    | @insert t U _ ih =>
      intro hU
      obtain ⟨St, hSt, htS⟩ :=
        exists_finset_subset_mem_span_int (hU t (Finset.mem_insert_self t U))
      obtain ⟨SU, hSU, hUS⟩ := ih fun u hu ↦ hU u (Finset.mem_insert_of_mem hu)
      refine ⟨St ∪ SU, ?_, ?_⟩
      · simp only [Finset.coe_union, Set.union_subset_iff]
        exact ⟨hSt, hSU⟩
      · simp only [Finset.coe_insert, Set.insert_subset_iff]
        refine ⟨Submodule.span_mono (by simp) htS, ?_⟩
        exact hUS.trans (Submodule.span_mono (by simp))
  · rintro ⟨S, _, hS⟩
    rw [isKRegular_def, ← hS]
    exact ⟨S, rfl⟩

/-- For `2 ≤ k`, a `(ℤ, k)`-regular sequence with finite range is `k`-automatic. -/
theorem IsKRegular.isAutomatic_of_finite_range [NeZero k] (ha : IsKRegular ℤ k a) (hk : 2 ≤ k)
    (hrange : (Set.range a).Finite) : IsAutomatic k a := by
  classical
  obtain ⟨S, hSk, hSspan⟩ := isKRegular_int_iff_exists_finset_subset_kernel_span.mp ha
  have hval : ∀ s ∈ S, ∀ n : ℕ, s n ∈ Set.range a := by
    intro s hs n
    obtain ⟨e, r, _, rfl⟩ := mem_kernel.mp (hSk hs)
    exact Set.mem_range_self _
  let ev : ℕ → (S → M) := fun n s ↦ s.val n
  have hev_sub : Set.range ev ⊆ {g : S → M | ∀ s : S, g s ∈ Set.range a} := by
    rintro _ ⟨n, rfl⟩ s
    exact hval s.val s.property n
  have hev_fin : (Set.range ev).Finite := (Set.Finite.pi' fun _ ↦ hrange).subset hev_sub
  have : Fintype (Set.range ev) := hev_fin.fintype
  let pick : Set.range ev → ℕ := fun g ↦ Classical.choose g.property
  let I : Finset ℕ := Finset.univ.image pick
  have hI : ∀ n : ℕ, ∃ i ∈ I, ∀ s ∈ S, s n = s i := by
    intro n
    let g : Set.range ev := ⟨ev n, Set.mem_range_self n⟩
    refine ⟨pick g, Finset.mem_image_of_mem pick (Finset.mem_univ g), fun s hs ↦ ?_⟩
    have hg : ev (pick g) = ev n := Classical.choose_spec g.property
    exact (congrFun hg ⟨s, hs⟩).symm
  let A : Submodule ℤ (ℕ → M) :=
    { carrier := {b | ∀ n m : ℕ, (∀ s ∈ S, s n = s m) → b n = b m}
      zero_mem' := fun _ _ _ ↦ rfl
      add_mem' := fun hb₁ hb₂ n m hnm ↦
        congrArg₂ (· + ·) (hb₁ n m hnm) (hb₂ n m hnm)
      smul_mem' := fun c _ hb n m hnm ↦
        congrArg (c • ·) (hb n m hnm) }
  have hSA : Submodule.span ℤ (S : Set (ℕ → M)) ≤ A :=
    Submodule.span_le.mpr fun s hs n m hnm ↦ hnm s hs
  let res : (ℕ → M) → (I → M) := fun b i ↦ b i.val
  have hinj : (kernel k a).InjOn res := by
    intro b₁ hb₁ b₂ hb₂ hres
    have hb₁A : b₁ ∈ A := hSA (hSspan ▸ Submodule.subset_span hb₁)
    have hb₂A : b₂ ∈ A := hSA (hSspan ▸ Submodule.subset_span hb₂)
    funext n
    obtain ⟨i, hi, hni⟩ := hI n
    rw [hb₁A n i hni, hb₂A n i hni]
    exact congrFun hres ⟨i, hi⟩
  have himg_sub : res '' kernel k a ⊆ {g : I → M | ∀ i : I, g i ∈ Set.range a} := by
    rintro _ ⟨b, hb, rfl⟩ i
    obtain ⟨e, r, _, rfl⟩ := mem_kernel.mp hb
    exact Set.mem_range_self _
  have hker_fin : (kernel k a).Finite :=
    Set.Finite.of_finite_image ((Set.Finite.pi' fun _ ↦ hrange).subset himg_sub) hinj
  exact isAutomatic_of_finite_kernel hk hker_fin

/-- For `2 ≤ k`, a sequence with finite range is `(ℤ, k)`-regular if and only if it is
`k`-automatic. -/
theorem isKRegular_iff_isAutomatic_of_finite_range [NeZero k] (hk : 2 ≤ k)
    (hrange : (Set.range a).Finite) : IsKRegular ℤ k a ↔ IsAutomatic k a :=
  ⟨fun ha ↦ ha.isAutomatic_of_finite_range hk hrange, IsAutomatic.isKRegular⟩

/-- For `2 ≤ k`, every `(ℤ, k)`-regular sequence valued in a finite additive commutative group `M`
is `k`-automatic. -/
theorem IsKRegular.isAutomatic_of_finite_target [NeZero k] [Finite M] (ha : IsKRegular ℤ k a)
    (hk : 2 ≤ k) : IsAutomatic k a :=
  ha.isAutomatic_of_finite_range hk (Set.toFinite (Set.range a))

end FiniteRange

/-! ### Homomorphisms, pointwise products, and affine decimations -/

section HomomorphismAndProducts

private lemma isKRegular_int_iff_exists_fg_superset {k : ℕ} {M : Type*} [AddCommGroup M]
    {a : ℕ → M} :
    IsKRegular ℤ k a ↔ ∃ N : Submodule ℤ (ℕ → M), N.FG ∧ kernel k a ⊆ N := by
  constructor
  · intro ha
    exact ⟨Submodule.span ℤ (kernel k a), (isKRegular_iff ℤ k a).mp ha, Submodule.subset_span⟩
  · rintro ⟨N, hN, hsub⟩
    exact (isKRegular_iff ℤ k a).mpr (Submodule.FG.of_le hN (Submodule.span_le.mpr hsub))

private lemma isKRegular_int_iff_exists_finset_span {k : ℕ} {M : Type*} [AddCommGroup M]
    {a : ℕ → M} :
    IsKRegular ℤ k a ↔ ∃ S : Finset (ℕ → M), kernel k a ⊆ Submodule.span ℤ (S : Set (ℕ → M)) := by
  rw [isKRegular_int_iff_exists_fg_superset]
  constructor
  · rintro ⟨N, ⟨S, rfl⟩, hsub⟩
    exact ⟨S, hsub⟩
  · rintro ⟨S, hsub⟩
    exact ⟨Submodule.span ℤ (S : Set (ℕ → M)), ⟨S, rfl⟩, hsub⟩

/-- Post-composition with an `R`-linear map preserves `(R, k)`-regularity. -/
theorem IsKRegular.comp_linearMap {k : ℕ} {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] {a : ℕ → M}
    (ha : IsKRegular R k a) (f : M →ₗ[R] N) : IsKRegular R k fun n ↦ f (a n) := by
  let F : (ℕ → M) →ₗ[R] (ℕ → N) :=
    { toFun := fun b n ↦ f (b n)
      map_add' := fun b₁ b₂ ↦ by funext n; exact f.map_add _ _
      map_smul' := fun c b ↦ by funext n; exact f.map_smul c _ }
  have hker : kernel k (fun n ↦ f (a n)) = F '' kernel k a := by
    ext g
    simp only [mem_kernel, Set.mem_image]
    constructor
    · rintro ⟨e, r, hr, rfl⟩
      exact ⟨fun n ↦ a (k ^ e * n + r), ⟨e, r, hr, rfl⟩, rfl⟩
    · rintro ⟨b, ⟨e, r, hr, rfl⟩, rfl⟩
      exact ⟨e, r, hr, rfl⟩
  rw [isKRegular_iff, hker, ← Submodule.map_span]
  exact ((isKRegular_iff R k a).mp ha).map F

/-- Post-composition with an additive group homomorphism preserves `(ℤ, k)`-regularity. -/
theorem IsKRegular.comp_hom {k : ℕ} {M N : Type*} [AddCommGroup M] [AddCommGroup N] {a : ℕ → M}
    (ha : IsKRegular ℤ k a) (f : M →+ N) : IsKRegular ℤ k fun n ↦ f (a n) :=
  ha.comp_linearMap f.toIntLinearMap

/-- Constant scalar multiplication by `c : A` over any semiring `A` preserves
`(ℤ, k)`-regularity. -/
theorem IsKRegular.const_smul {k : ℕ} {A M : Type*} [Semiring A] [AddCommGroup M] [Module A M]
    (c : A) {a : ℕ → M} (ha : IsKRegular ℤ k a) : IsKRegular ℤ k (c • a) :=
  ha.comp_hom
    { toFun := (c • ·)
      map_zero' := smul_zero c
      map_add' := fun x y ↦ smul_add c x y }

/-- Pointwise scalar multiplication by a `(ℤ, k)`-regular scalar sequence `r : ℕ → A` preserves
`(ℤ, k)`-regularity. -/
theorem IsKRegular.pointwise_smul {k : ℕ} {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {r : ℕ → A} {a : ℕ → M} (hr : IsKRegular ℤ k r) (ha : IsKRegular ℤ k a) :
    IsKRegular ℤ k (r • a) := by
  obtain ⟨Sr, hSr⟩ := isKRegular_int_iff_exists_finset_span.mp hr
  obtain ⟨Sa, hSa⟩ := isKRegular_int_iff_exists_finset_span.mp ha
  let P : Set (ℕ → M) := Set.image2 (· • ·) (Sr : Set (ℕ → A)) (Sa : Set (ℕ → M))
  have hP_fin : P.Finite := Sr.finite_toSet.image2 _ Sa.finite_toSet
  refine isKRegular_int_iff_exists_fg_superset.mpr
    ⟨Submodule.span ℤ P, Submodule.fg_span hP_fin, ?_⟩
  have hspan_mem : ∀ u ∈ Submodule.span ℤ (Sr : Set (ℕ → A)),
      ∀ v ∈ Submodule.span ℤ (Sa : Set (ℕ → M)), u • v ∈ Submodule.span ℤ P := by
    have hgen : ∀ u ∈ (Sr : Set (ℕ → A)),
        ∀ v ∈ Submodule.span ℤ (Sa : Set (ℕ → M)), u • v ∈ Submodule.span ℤ P := by
      intro u hu v hv
      induction hv using Submodule.span_induction with
      | mem v hv => exact Submodule.subset_span ⟨u, hu, v, hv, rfl⟩
      | zero => simp
      | add v₁ v₂ _ _ ih₁ ih₂ =>
        simpa [smul_add] using Submodule.add_mem _ ih₁ ih₂
      | smul c v _ ih =>
        have hsmul : u • (c • v) = c • (u • v) := by
          funext n
          exact smul_comm (u n) c (v n)
        rw [hsmul]
        exact Submodule.smul_mem _ c ih
    intro u hu v hv
    induction hu using Submodule.span_induction with
    | mem u hu => exact hgen u hu v hv
    | zero => simp
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      simpa [add_smul] using Submodule.add_mem _ ih₁ ih₂
    | smul c u _ ih =>
      have hsmul : (c • u) • v = c • (u • v) := by
        funext n
        let f : A →+ M :=
          { toFun := fun s ↦ s • v n
            map_zero' := zero_smul A (v n)
            map_add' := fun s₁ s₂ ↦ add_smul s₁ s₂ (v n) }
        exact f.map_zsmul c (u n)
      rw [hsmul]
      exact Submodule.smul_mem _ c ih
  intro b hb
  obtain ⟨e, j, hj, rfl⟩ := mem_kernel.mp hb
  exact hspan_mem _ (hSr (mem_kernel.mpr ⟨e, j, hj, rfl⟩)) _
    (hSa (mem_kernel.mpr ⟨e, j, hj, rfl⟩))

/-- Pointwise multiplication in a commutative ring `A` preserves `(ℤ, k)`-regularity. -/
theorem IsKRegular.mul_int {k : ℕ} {A : Type*} [CommRing A] {a b : ℕ → A}
    (ha : IsKRegular ℤ k a) (hb : IsKRegular ℤ k b) : IsKRegular ℤ k (a * b) :=
  ha.pointwise_smul hb

end HomomorphismAndProducts

section AffineDecimation

variable {R : Type*} [Ring R] [IsNoetherianRing R] {M : Type*} [AddCommGroup M] [Module R M]
variable {k : ℕ}

/-- Precomposing an `(R, k)`-regular sequence with any affine map `n ↦ m * n + c` (`m, c : ℕ`)
preserves `(R, k)`-regularity over a left-Noetherian ring `R`. -/
theorem IsKRegular.comp_mul_add_of_isNoetherianRing {a : ℕ → M} (ha : IsKRegular R k a)
    (m c : ℕ) : IsKRegular R k fun n ↦ a (m * n + c) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · let L : Fin (m + c) → (ℕ → M) →ₗ[R] (ℕ → M) := fun j ↦
      { toFun := fun b n ↦ b (m * n + j.val)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let P := Submodule.span R (kernel k a)
    let N : Submodule R (ℕ → M) := ⨆ j : Fin (m + c), P.map (L j)
    have hN : N.FG := Submodule.fg_iSup _ fun j ↦ ((isKRegular_iff R k a).mp ha).map (L j)
    have hsub : kernel k (fun n ↦ a (m * n + c)) ⊆ (N : Set (ℕ → M)) := by
      intro g hg
      obtain ⟨b, hb, j, hj, rfl⟩ := kernel_comp_mul_add_subset hm c a hg
      exact Submodule.mem_iSup_of_mem ⟨j, hj⟩ (Submodule.mem_map_of_mem (Submodule.subset_span hb))
    exact (isKRegular_iff R k _).mpr (Submodule.FG.of_le hN (Submodule.span_le.mpr hsub))

/-- Precomposing an `(R, k)`-regular sequence with left multiplication `n ↦ m * n` preserves
`(R, k)`-regularity over a left-Noetherian ring `R`. -/
theorem IsKRegular.comp_mul_left {a : ℕ → M} (ha : IsKRegular R k a) (m : ℕ) :
    IsKRegular R k fun n ↦ a (m * n) := by
  simpa using ha.comp_mul_add_of_isNoetherianRing m 0

/-- Precomposing an `(R, k)`-regular sequence with right multiplication `n ↦ n * m` preserves
`(R, k)`-regularity over a left-Noetherian ring `R`. -/
theorem IsKRegular.comp_mul_right {a : ℕ → M} (ha : IsKRegular R k a) (m : ℕ) :
    IsKRegular R k fun n ↦ a (n * m) := by
  simp_rw [Nat.mul_comm _ m]
  exact ha.comp_mul_left m

end AffineDecimation

/-! ### Cauchy convolution closure over arbitrary commutative rings -/

section CauchyConvolution

private lemma cartier_X_pow_mul_expand {R : Type*} [CommRing R] {k d : ℕ} (hk : k ≠ 0)
    (hd : d < k) (m : ℕ) (W : R⟦X⟧) :
    PowerSeries.cartier R k d ((PowerSeries.X : R⟦X⟧) ^ m * PowerSeries.expand k hk W) =
      if m % k = d then (PowerSeries.X : R⟦X⟧) ^ (m / k) * W else 0 := by
  have hpow : (PowerSeries.X : R⟦X⟧) ^ m =
      PowerSeries.expand k hk ((PowerSeries.X : R⟦X⟧) ^ (m / k)) *
        (PowerSeries.X : R⟦X⟧) ^ (m % k) := by
    rw [map_pow, PowerSeries.expand_X, ← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [hpow, mul_right_comm, ← map_mul, PowerSeries.cartier_expand_mul k d hk hd]
  have hmono : (PowerSeries.X : R⟦X⟧) ^ (m % k) = PowerSeries.monomial (m % k) (1 : R) := by
    simp [PowerSeries.X_pow_eq]
  rw [hmono, PowerSeries.cartier_monomial k d (m % k) hd (1 : R)]
  have hmod : m % k % k = m % k := Nat.mod_eq_of_lt (Nat.mod_lt m (Nat.pos_of_ne_zero hk))
  have hdiv : m % k / k = 0 := Nat.div_eq_of_lt (Nat.mod_lt m (Nat.pos_of_ne_zero hk))
  rw [hmod, hdiv]
  split_ifs with heq
  · simp
  · simp

private lemma cartier_X_pow_mul_mul {R : Type*} [CommRing R] {k d : ℕ} (hk : k ≠ 0)
    (hd : d < k) (t : ℕ) (U V : R⟦X⟧) :
    PowerSeries.cartier R k d ((PowerSeries.X : R⟦X⟧) ^ t * (U * V)) =
      ∑ r ∈ Finset.range k, ∑ s ∈ Finset.range k,
        if (r + s + t) % k = d then
          (PowerSeries.X : R⟦X⟧) ^ ((r + s + t) / k) *
            (PowerSeries.cartier R k r U * PowerSeries.cartier R k s V)
        else 0 := by
  have hUV : (PowerSeries.X : R⟦X⟧) ^ t * (U * V) =
      ∑ r ∈ Finset.range k, ∑ s ∈ Finset.range k,
        (PowerSeries.X : R⟦X⟧) ^ t *
          ((PowerSeries.X : R⟦X⟧) ^ r * PowerSeries.expand k hk (PowerSeries.cartier R k r U) *
            ((PowerSeries.X : R⟦X⟧) ^ s *
              PowerSeries.expand k hk (PowerSeries.cartier R k s V))) := by
    conv_lhs =>
      rw [PowerSeries.sum_X_pow_mul_expand_cartier k hk U,
        PowerSeries.sum_X_pow_mul_expand_cartier k hk V,
        Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [hUV, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hterm :
      (PowerSeries.X : R⟦X⟧) ^ t *
          ((PowerSeries.X : R⟦X⟧) ^ r * PowerSeries.expand k hk (PowerSeries.cartier R k r U) *
            ((PowerSeries.X : R⟦X⟧) ^ s *
              PowerSeries.expand k hk (PowerSeries.cartier R k s V))) =
        (PowerSeries.X : R⟦X⟧) ^ (r + s + t) *
          PowerSeries.expand k hk (PowerSeries.cartier R k r U * PowerSeries.cartier R k s V) := by
    rw [map_mul]
    ring
  rw [hterm, cartier_X_pow_mul_expand hk hd]

private lemma submodule_span_mk_fg_and_cartier {k : ℕ} {R : Type*} [CommRing R] {a : ℕ → R}
    (ha : IsKRegular ℤ k a) :
    let M := Submodule.span ℤ (PowerSeries.mk '' kernel k a)
    M.FG ∧ PowerSeries.mk a ∈ M ∧
      ∀ U ∈ M, ∀ r < k, PowerSeries.cartier R k r U ∈ M := by
  let mkLM : (ℕ → R) →ₗ[ℤ] R⟦X⟧ :=
    { toFun := PowerSeries.mk
      map_add' := fun u v ↦ by ext n; simp
      map_smul' := fun c u ↦ by ext n; simp }
  let M : Submodule ℤ R⟦X⟧ := (Submodule.span ℤ (kernel k a)).map mkLM
  have hMeq : M = Submodule.span ℤ (PowerSeries.mk '' kernel k a) := by
    dsimp [M]
    rw [Submodule.map_span]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← hMeq]
    exact ((isKRegular_iff ℤ k a).mp ha).map mkLM
  · exact Submodule.subset_span ⟨a, self_mem_kernel k a, rfl⟩
  · intro U hU r hr
    induction hU using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨b, hb, rfl⟩ := hmem
      have hcart : PowerSeries.cartier R k r (PowerSeries.mk b) =
          PowerSeries.mk (fun n ↦ b (k * n + r)) := by
        ext n
        simp
      rw [hcart]
      exact Submodule.subset_span
        ⟨fun n ↦ b (k * n + r), kernel_subset hb (apply_mul_add_mem_kernel hr), rfl⟩
    | zero => simp
    | add x y _ _ ihx ihy =>
      rw [map_add]
      exact Submodule.add_mem _ ihx ihy
    | smul c x _ ih =>
      rw [map_zsmul]
      exact Submodule.smul_mem _ c ih

/-- Over any commutative ring `R` and any nonzero base `k`, the Cauchy convolution `cauchyConv a b`
of two `(ℤ, k)`-regular sequences `a, b : ℕ → R` is `(ℤ, k)`-regular. -/
theorem IsKRegular.cauchyConv {k : ℕ} [NeZero k] {R : Type*} [CommRing R] {a b : ℕ → R}
    (ha : IsKRegular ℤ k a) (hb : IsKRegular ℤ k b) : IsKRegular ℤ k (TauCeti.cauchyConv a b) := by
  classical
  have hk : k ≠ 0 := NeZero.ne k
  let Ma := Submodule.span ℤ (PowerSeries.mk '' kernel k a)
  let Mb := Submodule.span ℤ (PowerSeries.mk '' kernel k b)
  obtain ⟨hMa_fg, ha_mem, ha_cart⟩ := submodule_span_mk_fg_and_cartier ha
  obtain ⟨hMb_fg, hb_mem, hb_cart⟩ := submodule_span_mk_fg_and_cartier hb
  obtain ⟨Sa, hSa⟩ := hMa_fg
  obtain ⟨Sb, hSb⟩ := hMb_fg
  let gen : Finset R⟦X⟧ :=
    (Sa ×ˢ Sb).image (fun p ↦ p.1 * p.2) ∪
      (Sa ×ˢ Sb).image (fun p ↦ (PowerSeries.X : R⟦X⟧) * (p.1 * p.2))
  let N : Submodule ℤ R⟦X⟧ := Submodule.span ℤ (gen : Set R⟦X⟧)
  have hN_fg : N.FG := ⟨gen, rfl⟩
  have hprod_mem : ∀ U ∈ Ma, ∀ V ∈ Mb,
      U * V ∈ N ∧ (PowerSeries.X : R⟦X⟧) * (U * V) ∈ N := by
    have hgen : ∀ U ∈ Sa, ∀ V ∈ Mb,
        U * V ∈ N ∧ (PowerSeries.X : R⟦X⟧) * (U * V) ∈ N := by
      intro U hU V hV
      dsimp [Mb] at hV
      rw [← hSb] at hV
      induction hV using Submodule.span_induction with
      | mem V hV =>
        refine ⟨Submodule.subset_span ?_, Submodule.subset_span ?_⟩
        · exact Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(U, V), Finset.mem_product.mpr ⟨hU, hV⟩, rfl⟩))
        · exact Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(U, V), Finset.mem_product.mpr ⟨hU, hV⟩, rfl⟩))
      | zero => simp
      | add V₁ V₂ _ _ ih₁ ih₂ =>
        constructor
        · simpa [mul_add] using Submodule.add_mem _ ih₁.1 ih₂.1
        · simpa [mul_add] using Submodule.add_mem _ ih₁.2 ih₂.2
      | smul c V _ ih =>
        constructor
        · rw [mul_smul_comm]
          exact Submodule.smul_mem _ c ih.1
        · rw [mul_smul_comm, mul_smul_comm]
          exact Submodule.smul_mem _ c ih.2
    intro U hU V hV
    dsimp [Ma] at hU
    rw [← hSa] at hU
    induction hU using Submodule.span_induction with
    | mem U hU => exact hgen U hU V hV
    | zero => simp
    | add U₁ U₂ _ _ ih₁ ih₂ =>
      constructor
      · simpa [add_mul] using Submodule.add_mem _ ih₁.1 ih₂.1
      · simpa [add_mul, mul_add] using Submodule.add_mem _ ih₁.2 ih₂.2
    | smul c U _ ih =>
      constructor
      · rw [smul_mul_assoc]
        exact Submodule.smul_mem _ c ih.1
      · rw [smul_mul_assoc, mul_smul_comm]
        exact Submodule.smul_mem _ c ih.2
  have hN_cart : ∀ W ∈ N, ∀ d < k, PowerSeries.cartier R k d W ∈ N := by
    intro W hW d hd
    induction hW using Submodule.span_induction with
    | mem W hW =>
      have hsplit : (∃ U ∈ Sa, ∃ V ∈ Sb, W = U * V) ∨
          (∃ U ∈ Sa, ∃ V ∈ Sb, W = (PowerSeries.X : R⟦X⟧) * (U * V)) := by
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hW) with h | h
        · obtain ⟨⟨U, V⟩, hUV, rfl⟩ := Finset.mem_image.mp h
          exact Or.inl ⟨U, (Finset.mem_product.mp hUV).1, V, (Finset.mem_product.mp hUV).2, rfl⟩
        · obtain ⟨⟨U, V⟩, hUV, rfl⟩ := Finset.mem_image.mp h
          exact Or.inr ⟨U, (Finset.mem_product.mp hUV).1, V, (Finset.mem_product.mp hUV).2, rfl⟩
      have hX_mem : ∀ (t : ℕ) (_ht : t ≤ 1) {U V : R⟦X⟧}, U ∈ Ma → V ∈ Mb →
          PowerSeries.cartier R k d ((PowerSeries.X : R⟦X⟧) ^ t * (U * V)) ∈ N := by
        intro t ht U V hU hV
        rw [cartier_X_pow_mul_mul hk hd]
        refine Submodule.sum_mem _ fun r hr ↦ Submodule.sum_mem _ fun s hs ↦ ?_
        split_ifs
        · have hrk : r < k := Finset.mem_range.mp hr
          have hsk : s < k := Finset.mem_range.mp hs
          have hq : (r + s + t) / k < 2 := by
            rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hk)]
            omega
          have hpair := hprod_mem _ (ha_cart U hU r hrk) _ (hb_cart V hV s hsk)
          have hq01 : ∀ q : ℕ, q < 2 → q = 0 ∨ q = 1 := fun q hq' ↦ by omega
          rcases hq01 _ hq with hq0 | hq1
          · rw [hq0, pow_zero, one_mul]
            exact hpair.1
          · rw [hq1, pow_one]
            exact hpair.2
        · exact Submodule.zero_mem _
      have mem_Ma : ∀ U ∈ Sa, U ∈ Ma := fun U hU ↦ by
        dsimp [Ma]
        rw [← hSa]
        exact Submodule.subset_span hU
      have mem_Mb : ∀ V ∈ Sb, V ∈ Mb := fun V hV ↦ by
        dsimp [Mb]
        rw [← hSb]
        exact Submodule.subset_span hV
      rcases hsplit with ⟨U, hU, V, hV, rfl⟩ | ⟨U, hU, V, hV, rfl⟩
      · simpa using hX_mem 0 (Nat.zero_le 1) (mem_Ma U hU) (mem_Mb V hV)
      · simpa using hX_mem 1 le_rfl (mem_Ma U hU) (mem_Mb V hV)
    | zero => simp
    | add x y _ _ ihx ihy =>
      rw [map_add]
      exact Submodule.add_mem _ ihx ihy
    | smul c x _ ih =>
      rw [map_zsmul]
      exact Submodule.smul_mem _ c ih
  let coeffLM : R⟦X⟧ →ₗ[ℤ] (ℕ → R) :=
    { toFun := fun F n ↦ PowerSeries.coeff n F
      map_add' := fun F G ↦ by funext n; simp
      map_smul' := fun c F ↦ by funext n; simp }
  let N' : Submodule ℤ (ℕ → R) := N.map coeffLM
  have hN'_fg : N'.FG := hN_fg.map coeffLM
  have hconv_mem : TauCeti.cauchyConv a b ∈ N' := by
    refine ⟨PowerSeries.mk a * PowerSeries.mk b, (hprod_mem _ ha_mem _ hb_mem).1, ?_⟩
    funext n
    simp [coeffLM, ← PowerSeries.mk_cauchyConv]
  have hN'_step : ∀ u ∈ N', ∀ d < k, (fun n ↦ u (k * n + d)) ∈ N' := by
    rintro _ ⟨W, hW, rfl⟩ d hd
    refine ⟨PowerSeries.cartier R k d W, hN_cart W hW d hd, ?_⟩
    funext n
    simp [coeffLM]
  exact isKRegular_iff_exists_submodule_fg.mpr ⟨N', hN'_fg, hconv_mem, hN'_step⟩

/-- Over any commutative ring `R` and any nonzero base `k`, the Cauchy product of any finite
`Finset`-indexed family of `(ℤ, k)`-regular sequences is `(ℤ, k)`-regular. -/
theorem IsKRegular.finsetProd_cauchyConv {k : ℕ} [NeZero k] {ι R : Type*} [CommRing R]
    (s : Finset ι) {f : ι → ℕ → R} (hf : ∀ i ∈ s, IsKRegular ℤ k (f i)) :
    IsKRegular ℤ k fun n ↦ PowerSeries.coeff n (∏ i ∈ s, PowerSeries.mk (f i)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hfin : (Function.support fun n : ℕ ↦ PowerSeries.coeff n (1 : R⟦X⟧)).Finite := by
      refine (Set.finite_singleton 0).subset ?_
      intro n hn
      by_contra hne
      have hne0 : n ≠ 0 := by simpa using hne
      apply hn
      simp [PowerSeries.coeff_one, hne0]
    simpa using isKRegular_of_finite_support k hfin
  | @insert i s hi ih =>
    have heq :
        (fun n ↦ PowerSeries.coeff n (∏ j ∈ insert i s, PowerSeries.mk (f j))) =
          TauCeti.cauchyConv (f i)
            (fun n ↦ PowerSeries.coeff n (∏ j ∈ s, PowerSeries.mk (f j))) := by
      funext n
      rw [Finset.prod_insert hi, PowerSeries.coeff_mul_eq_cauchyConv]
      simp [TauCeti.cauchyConv_def]
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).cauchyConv
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Over any commutative ring `R` and any nonzero base `k`, every `m`-fold iterated Cauchy power
of a `(ℤ, k)`-regular sequence `a : ℕ → R` is `(ℤ, k)`-regular. -/
theorem IsKRegular.cauchyPow {k : ℕ} [NeZero k] {R : Type*} [CommRing R] {a : ℕ → R}
    (ha : IsKRegular ℤ k a) (m : ℕ) :
    IsKRegular ℤ k fun n ↦ PowerSeries.coeff n ((PowerSeries.mk a) ^ m) := by
  simpa using IsKRegular.finsetProd_cauchyConv (k := k) (Finset.range m) (f := fun _ ↦ a)
    fun _ _ ↦ ha

end CauchyConvolution

/-! ### Concrete separating witnesses -/

section Witnesses

/-- The mixed arithmetic-automatic sequence `n ↦ 4 * (n : ℤ) - thueMorseSign n + 1` is
`(ℤ, 2)`-regular. -/
theorem isKRegular_two_id_sub_thueMorseSign :
    IsKRegular ℤ 2 fun n : ℕ ↦ 4 * (n : ℤ) - thueMorseSign n + 1 :=
  (((isKRegular_const 2 (4 : ℤ)).mul (isKRegular_two_natCastInt)).sub
    (isKRegular_of_isAutomatic isAutomatic_thueMorseSign)).add (isKRegular_const 2 (1 : ℤ))

/-- Over `ℤ`, the Cauchy self-convolution of the constant sequence `1` (namely `n ↦ (n + 1 : ℤ)`)
is `(ℤ, 2)`-regular, even though it fails to be `2`-automatic. -/
theorem isKRegular_cauchyConv_const_one_int :
    IsKRegular ℤ 2 (TauCeti.cauchyConv (fun _ : ℕ ↦ (1 : ℤ)) (fun _ ↦ 1)) :=
  (isKRegular_const 2 (1 : ℤ)).cauchyConv (isKRegular_const 2 (1 : ℤ))

end Witnesses

end PaperLib.Computability
