module

public import PaperLib.Algebra.Tropical.NewtonPolytope
public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Combinatorics.Young.HookSum
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import PaperLib.Combinatorics.Young.DominanceKostka
import PaperLib.LinearAlgebra.Matrix.Majorization.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Saturated Newton Polytopes, Rado's Theorem for Schur Polynomials, and SSYT Column Splitting

This module develops three interconnected foundations linking multivariate Newton polytopes,
majorization, Schur polynomials, and semistandard Young tableaux:

1. **Saturated Newton polytopes (`MvPolynomial.HasSaturatedNewtonPolytope`)**:
   a multivariate polynomial `f : MvPolynomial ι R` has a saturated Newton polytope (SNP) when
   every integer lattice point in `f.newtonPolytope` lies in `f.exponentSupport`. We establish
   general SNP criteria for `0`, monomials, constants, `1`, arbitrary `Finsupp` equivalence, and
   exact support/polytope union formulas for finite sums with nonnegative coefficients.
2. **Rado's theorem and SNP for Schur polynomials**:
   over any commutative semiring `R` of characteristic zero (`[CharZero R]`), for every `N` and
   Young diagram `μ` with `μ.colLen 0 ≤ N`, the support of `TauCeti.diagramSchurPoly N R μ`
   consists precisely of the exponent vectors majorized by `(μ.rowLen 0, …, μ.rowLen (N - 1))`,
   its Newton polytope equals the permutohedron `convexHull ℝ {σ · μ}`, and
   `TauCeti.diagramSchurPoly N R μ` has a saturated Newton polytope. Moreover, Newton polytope
   and support inclusion `s_λ ⊆ s_μ` are both equivalent to `λ.card = μ.card ∧ μ.Dominates λ`.
   Sharpness is witnessed by `X₀² + X₁²` (not SNP) and `(2, 1, 0)` in 3 variables (SNP).
3. **Row-wise addition of Young diagrams and SSYT column-splitting decomposition**:
   `YoungDiagram.rowAdd`, `YoungDiagram.rowNSmul`, and `YoungDiagram.rowSumFin` construct row-wise
   sums and scalar multiples of Young diagrams, and explicit strictly monotone column maps split
   every (bounded) semistandard Young tableau of shape `μ.rowAdd ν` or `rowSumFin f` into
   tableaux on the summands whose contents (and weights) sum to the original.

## Main declarations

- `MvPolynomial.HasSaturatedNewtonPolytope`, `MvPolynomial.hasSaturatedNewtonPolytope_def`,
  `MvPolynomial.hasSaturatedNewtonPolytope_iff`,
  `MvPolynomial.hasSaturatedNewtonPolytope_iff_forall_finsupp`
- `MvPolynomial.support_sum_eq_biUnion_of_nonneg`,
  `MvPolynomial.exponentSupport_sum_eq_biUnion_of_nonneg`,
  `MvPolynomial.newtonPolytope_sum_eq_convexHull_biUnion_of_nonneg`,
  `MvPolynomial.newtonPolytope_add_eq_convexHull_union_of_nonneg`
- `MvPolynomial.mem_support_diagramSchurPoly_iff`, `MvPolynomial.newtonPolytope_diagramSchurPoly`,
  `MvPolynomial.mem_newtonPolytope_diagramSchurPoly_iff`,
  `MvPolynomial.hasSaturatedNewtonPolytope_diagramSchurPoly`,
  `MvPolynomial.newtonPolytope_diagramSchurPoly_subset_iff`,
  `MvPolynomial.support_diagramSchurPoly_subset_iff`
- `MvPolynomial.not_hasSaturatedNewtonPolytope_X_sq_add_X_sq`,
  `MvPolynomial.exists_diagramSchurPoly_hasSaturatedNewtonPolytope`
- `YoungDiagram.rowAdd`, `YoungDiagram.rowNSmul`, `YoungDiagram.rowSumFin`
- `YoungDiagram.exists_ssyt_decomp_rowAdd`, `YoungDiagram.exists_boundedSSYT_decomp_rowAdd`,
  `YoungDiagram.exists_boundedSSYT_decomp_rowSumFin`

## References

* Su Ji Hong, George D. Nasr, *IDP for 2-Partition Maximal Symmetric Polytopes*,
  arXiv:2501.04191 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace MvPolynomial

/-! ### Part 1a: Saturated Newton polytopes and nonnegative polynomial sums -/

section SaturatedNewtonPolytope

variable {ι R : Type*} [CommSemiring R]

/-- A multivariate polynomial `f` has a **saturated Newton polytope** (SNP) if every integer
lattice point lying in `f.newtonPolytope` already belongs to `f.exponentSupport`. -/
def HasSaturatedNewtonPolytope (f : MvPolynomial ι R) : Prop :=
  ∀ z : ι → ℤ,
    (fun i ↦ (z i : ℝ)) ∈ f.newtonPolytope → (fun i ↦ (z i : ℝ)) ∈ f.exponentSupport

/-- Defining characterization of `MvPolynomial.HasSaturatedNewtonPolytope`. -/
theorem hasSaturatedNewtonPolytope_def (f : MvPolynomial ι R) :
    f.HasSaturatedNewtonPolytope ↔
      ∀ z : ι → ℤ,
        (fun i ↦ (z i : ℝ)) ∈ f.newtonPolytope → (fun i ↦ (z i : ℝ)) ∈ f.exponentSupport :=
  Iff.rfl

/-- Characterization of `MvPolynomial.HasSaturatedNewtonPolytope` for simplification. -/
@[simp]
theorem hasSaturatedNewtonPolytope_iff (f : MvPolynomial ι R) :
    f.HasSaturatedNewtonPolytope ↔
      ∀ z : ι → ℤ,
        (fun i ↦ (z i : ℝ)) ∈ f.newtonPolytope → (fun i ↦ (z i : ℝ)) ∈ f.exponentSupport :=
  Iff.rfl

/-- Extracting exponent-support membership from an integer point of a saturated Newton polytope.
-/
theorem HasSaturatedNewtonPolytope.mem_exponentSupport_of_mem_newtonPolytope
    {f : MvPolynomial ι R} (hf : f.HasSaturatedNewtonPolytope) {z : ι → ℤ}
    (hz : (fun i ↦ (z i : ℝ)) ∈ f.newtonPolytope) :
    (fun i ↦ (z i : ℝ)) ∈ f.exponentSupport :=
  hf z hz

/-- The zero polynomial trivially has a saturated Newton polytope. -/
theorem hasSaturatedNewtonPolytope_zero : (0 : MvPolynomial ι R).HasSaturatedNewtonPolytope := by
  rw [hasSaturatedNewtonPolytope_def]
  intro z hz
  simp at hz

/-- Every monomial `monomial u c` has a saturated Newton polytope. -/
theorem hasSaturatedNewtonPolytope_monomial (u : ι →₀ ℕ) (c : R) :
    (monomial u c : MvPolynomial ι R).HasSaturatedNewtonPolytope := by
  by_cases hc : c = 0
  · subst hc
    rw [monomial_zero]
    exact hasSaturatedNewtonPolytope_zero
  · rw [hasSaturatedNewtonPolytope_def]
    intro z hz
    rw [newtonPolytope_monomial_of_ne_zero u hc, Set.mem_singleton_iff] at hz
    rw [exponentSupport_monomial_of_ne_zero u hc, Set.mem_singleton_iff]
    exact hz

/-- Every constant polynomial `C c` has a saturated Newton polytope. -/
theorem hasSaturatedNewtonPolytope_C (c : R) :
    (C c : MvPolynomial ι R).HasSaturatedNewtonPolytope := by
  rw [← monomial_zero']
  exact hasSaturatedNewtonPolytope_monomial 0 c

/-- The multiplicative identity `1` has a saturated Newton polytope. -/
theorem hasSaturatedNewtonPolytope_one :
    (1 : MvPolynomial ι R).HasSaturatedNewtonPolytope := by
  rw [← map_one C]
  exact hasSaturatedNewtonPolytope_C 1

private theorem eq_zero_of_mem_newtonPolytope_of_notMem {f : MvPolynomial ι R}
    {S : Finset ι} (hS : ∀ u ∈ f.support, u.support ⊆ S) {x : ι → ℝ}
    (hx : x ∈ f.newtonPolytope) {i : ι} (hi : i ∉ S) : x i = 0 := by
  have hconv : Convex ℝ {y : ι → ℝ | y i = 0} := by
    intro a ha b hb s t _ _ _
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
    rw [ha, hb, mul_zero, mul_zero, add_zero]
  refine convexHull_min ?_ hconv hx
  rintro y ⟨u, hu, rfl⟩
  have hui : u i = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hi (hS u hu h)
  simp [exponentCast_apply, hui]

/-- Because every point of `f.newtonPolytope` has nonnegative finitely supported coordinates,
`f.HasSaturatedNewtonPolytope` is equivalent to every nonnegative integer exponent vector in
`f.newtonPolytope` lying in `f.support`. -/
theorem hasSaturatedNewtonPolytope_iff_forall_finsupp (f : MvPolynomial ι R) :
    f.HasSaturatedNewtonPolytope ↔
      ∀ u : ι →₀ ℕ, exponentCast u ∈ f.newtonPolytope → u ∈ f.support := by
  classical
  rw [hasSaturatedNewtonPolytope_def]
  constructor
  · intro hf u hu
    have hz : (fun i ↦ ((u i : ℤ) : ℝ)) ∈ f.newtonPolytope := by
      simpa [exponentCast_def] using hu
    have hmem := hf (fun i ↦ (u i : ℤ)) hz
    rw [show (fun i ↦ ((u i : ℤ) : ℝ)) = exponentCast u by ext i; simp,
      exponentCast_mem_exponentSupport_iff] at hmem
    exact hmem
  · intro hf z hz
    set S : Finset ι := f.support.biUnion Finsupp.support
    have hS : ∀ u ∈ f.support, u.support ⊆ S := fun u hu ↦
      Finset.subset_biUnion_of_mem Finsupp.support hu
    have hnonneg : ∀ i, 0 ≤ z i := fun i ↦ by
      exact_mod_cast nonneg_of_mem_newtonPolytope hz i
    have hvan : ∀ i ∉ S, z i = 0 := fun i hi ↦
      Int.cast_eq_zero.mp (eq_zero_of_mem_newtonPolytope_of_notMem hS hz hi)
    let u : ι →₀ ℕ := Finsupp.onFinset S (fun i ↦ (z i).toNat) fun i hi ↦ by
      by_contra hiS
      exact hi (by simp [hvan i hiS])
    have hu_cast : exponentCast u = fun i ↦ (z i : ℝ) := by
      ext i
      rw [exponentCast_apply]
      change (((z i).toNat : ℕ) : ℝ) = (z i : ℝ)
      exact_mod_cast Int.toNat_of_nonneg (hnonneg i)
    rw [← hu_cast] at hz ⊢
    exact exponentCast_mem_exponentSupport_iff.mpr (hf u hz)

end SaturatedNewtonPolytope

section NonnegSum

variable {α ι R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedAddMonoid R]

/-- For a finite family of polynomials with nonnegative coefficients, the support of the sum is
the union of the summand supports. -/
theorem support_sum_eq_biUnion_of_nonneg [DecidableEq ι] (s : Finset α)
    (f : α → MvPolynomial ι R) (hf : ∀ a ∈ s, ∀ u, 0 ≤ (f a).coeff u) :
    (∑ a ∈ s, f a).support = s.biUnion (fun a ↦ (f a).support) := by
  ext u
  rw [mem_support_iff, coeff_sum, Finset.mem_biUnion, ne_eq,
    Finset.sum_eq_zero_iff_of_nonneg (fun a ha ↦ hf a ha u)]
  push Not
  simp only [mem_support_iff, ne_eq]

/-- For a finite family of polynomials with nonnegative coefficients, the exponent support of the
sum is the union of the summand exponent supports. -/
theorem exponentSupport_sum_eq_biUnion_of_nonneg (s : Finset α) (f : α → MvPolynomial ι R)
    (hf : ∀ a ∈ s, ∀ u, 0 ≤ (f a).coeff u) :
    (∑ a ∈ s, f a).exponentSupport = ⋃ a ∈ s, (f a).exponentSupport := by
  classical
  have hsupp := support_sum_eq_biUnion_of_nonneg s f hf
  ext x
  simp only [mem_exponentSupport_iff, hsupp, Finset.mem_biUnion, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨u, ⟨a, ha, hua⟩, rfl⟩
    exact ⟨a, ha, u, hua, rfl⟩
  · rintro ⟨a, ha, u, hua, rfl⟩
    exact ⟨u, ⟨a, ha, hua⟩, rfl⟩

/-- For a finite family of polynomials with nonnegative coefficients, the Newton polytope of the
sum is the convex hull of the union of the summand Newton polytopes. -/
theorem newtonPolytope_sum_eq_convexHull_biUnion_of_nonneg (s : Finset α)
    (f : α → MvPolynomial ι R) (hf : ∀ a ∈ s, ∀ u, 0 ≤ (f a).coeff u) :
    (∑ a ∈ s, f a).newtonPolytope = convexHull ℝ (⋃ a ∈ s, (f a).newtonPolytope) := by
  rw [newtonPolytope_def, exponentSupport_sum_eq_biUnion_of_nonneg s f hf]
  refine Set.Subset.antisymm ?_ ?_
  · refine convexHull_mono ?_
    exact Set.iUnion₂_mono fun a _ ↦ subset_newtonPolytope (f a)
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro x hx
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨a, ha, hx'⟩ := hx
    have hsub : (f a).exponentSupport ⊆ ⋃ b ∈ s, (f b).exponentSupport :=
      Set.subset_biUnion_of_mem (u := fun b ↦ (f b).exponentSupport) ha
    exact convexHull_mono hsub hx'

/-- For two polynomials with nonnegative coefficients, the Newton polytope of their sum is the
convex hull of the union of their Newton polytopes. -/
theorem newtonPolytope_add_eq_convexHull_union_of_nonneg {f g : MvPolynomial ι R}
    (hf : ∀ u, 0 ≤ f.coeff u) (hg : ∀ u, 0 ≤ g.coeff u) :
    (f + g).newtonPolytope = convexHull ℝ (f.newtonPolytope ∪ g.newtonPolytope) := by
  let F : Bool → MvPolynomial ι R := fun b ↦ if b then f else g
  have hF : ∀ b ∈ (Finset.univ : Finset Bool), ∀ u, 0 ≤ (F b).coeff u := by
    intro b _ u
    cases b <;> simp [F, hf u, hg u]
  have hsum : ∑ b ∈ (Finset.univ : Finset Bool), F b = f + g := by
    simp [F]
  rw [← hsum, newtonPolytope_sum_eq_convexHull_biUnion_of_nonneg _ F hF]
  congr 1
  ext x
  simp [F, Bool.exists_bool, or_comm]

end NonnegSum

/-! ### Part 1b: Rado's theorem and SNP for Schur polynomials -/

section SchurPolytope

variable {R : Type*} [CommSemiring R] [CharZero R]

private theorem bounded_of_diagramKostka_content {N : ℕ} {μ : YoungDiagram}
    {d : Fin N →₀ ℕ} {T : SemistandardYoungTableau μ}
    (hT : ⇑T.content = ⇑(Finsupp.mapDomain Fin.val d)) {i c : ℕ} (hic : (i, c) ∈ μ) :
    T i c < N := by
  by_contra hlt
  have hne : T.content (T i c) ≠ 0 := by
    rw [← Finsupp.mem_support_iff, SemistandardYoungTableau.support_content]
    exact Finset.mem_image.mpr ⟨(i, c), (YoungDiagram.mem_cells _).mpr hic, rfl⟩
  have hzero : Finsupp.mapDomain Fin.val d (T i c) = 0 := by
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨y, hy⟩
    exact hlt (hy ▸ y.isLt)
  exact hne ((congrFun hT (T i c)).trans hzero)

private theorem majorizedBy_of_rowLen_dominates {N : ℕ} {lam μ : YoungDiagram}
    (hlam : lam.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ N)
    (hcard : lam.card = μ.card) (hdom : μ.Dominates lam) :
    TauCeti.MajorizedBy (fun i : Fin N ↦ (lam.rowLen i : ℝ))
      (fun i : Fin N ↦ (μ.rowLen i : ℝ)) := by
  let xlam : Fin N → ℝ := fun i ↦ (lam.rowLen i : ℝ)
  let xμ : Fin N → ℝ := fun i ↦ (μ.rowLen i : ℝ)
  have hxlam_anti : Antitone xlam := fun _ _ h ↦ Nat.cast_le.mpr (lam.rowLen_anti _ _ h)
  have hxμ_anti : Antitone xμ := fun _ _ h ↦ Nat.cast_le.mpr (μ.rowLen_anti _ _ h)
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [TauCeti.decSort_eq_self_of_antitone hxlam_anti,
      TauCeti.decSort_eq_self_of_antitone hxμ_anti,
      TauCeti.prefixSum_eq_sum_range k (fun i : ℕ ↦ (lam.rowLen i : ℝ)),
      TauCeti.prefixSum_eq_sum_range k (fun i : ℕ ↦ (μ.rowLen i : ℝ))]
    exact_mod_cast YoungDiagram.dominates_iff.mp hdom (min k N)
  · have hsum_lam : ∑ i : Fin N, lam.rowLen i = lam.card := by
      rw [Fin.sum_univ_eq_sum_range, YoungDiagram.card_eq_sum_range_rowLen lam hlam]
    have hsum_μ : ∑ i : Fin N, μ.rowLen i = μ.card := by
      rw [Fin.sum_univ_eq_sum_range, YoungDiagram.card_eq_sum_range_rowLen μ hμ]
    change ∑ i : Fin N, (lam.rowLen i : ℝ) = ∑ i : Fin N, (μ.rowLen i : ℝ)
    exact_mod_cast (hsum_lam.trans hcard).trans hsum_μ.symm

/-- **Monomial support of a Schur polynomial.** For `μ.colLen 0 ≤ N` and a characteristic-zero
commutative semiring `R`, an exponent vector `d : Fin N →₀ ℕ` appears with nonzero coefficient
in `TauCeti.diagramSchurPoly N R μ` if and only if `d` is majorized by the row lengths of `μ`. -/
theorem mem_support_diagramSchurPoly_iff {N : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ N) {d : Fin N →₀ ℕ} :
    d ∈ (TauCeti.diagramSchurPoly N R μ).support ↔
      TauCeti.MajorizedBy (fun i ↦ (d i : ℝ)) (fun i ↦ (μ.rowLen i : ℝ)) := by
  let x : Fin N → ℝ := fun i ↦ (d i : ℝ)
  let y : Fin N → ℝ := fun i ↦ (μ.rowLen i : ℝ)
  have hy_anti : Antitone y := fun _ _ h ↦ Nat.cast_le.mpr (μ.rowLen_anti _ _ h)
  let σ : Equiv.Perm (Fin N) := Tuple.sortDesc x
  let d' : Fin N →₀ ℕ := Finsupp.mapDomain σ.symm d
  have hd'_apply : ∀ i : Fin N, d' i = d (σ i) := fun i ↦ by
    simp [d']
  have hx'_anti : Antitone (fun i : Fin N ↦ (d' i : ℝ)) := by
    have hsort : (fun i : Fin N ↦ (d' i : ℝ)) = x ∘ σ := by
      ext i
      simp [x, hd'_apply]
    rw [hsort]
    exact Tuple.antitone_sortDesc x
  have hd'_anti : Antitone d' := fun a b hab ↦
    Nat.cast_le.mp (hx'_anti hab)
  have hd'_map : (fun i : Fin N ↦ (d' i : ℝ)) =
      fun i : Fin N ↦ ((Finsupp.mapDomain Fin.val d' (i : ℕ) : ℕ) : ℝ) := by
    ext i
    rw [Finsupp.mapDomain_apply_of_injective Fin.val_injective]
  have hsymm_coeff : (TauCeti.diagramSchurPoly N R μ).coeff d' =
      (TauCeti.diagramSchurPoly N R μ).coeff d := by
    have hren := TauCeti.isSymmetric_diagramSchurPoly N R μ σ.symm
    conv_lhs => rw [← hren, MvPolynomial.coeff_rename_mapDomain _ σ.symm.injective]
  constructor
  · intro hd
    have hne' : (TauCeti.diagramSchurPoly N R μ).coeff d' ≠ 0 := by
      rw [hsymm_coeff]
      exact mem_support_iff.mp hd
    have hne_k : TauCeti.diagramKostkaNumber μ (Finsupp.mapDomain Fin.val d) ≠ 0 := by
      intro hz
      have h0 : (TauCeti.diagramSchurPoly N R μ).coeff d = 0 := by
        rw [TauCeti.coeff_diagramSchurPoly, hz, Nat.cast_zero]
      exact mem_support_iff.mp hd h0
    obtain ⟨T, hT⟩ := TauCeti.diagramKostkaNumber_ne_zero_iff.mp hne_k
    have hsum_nat : ∑ i : Fin N, d i = μ.card := by
      have hmap : ∑ i : Fin N, d i =
          ∑ i ∈ Finset.range N, Finsupp.mapDomain Fin.val d i := by
        rw [← Fin.sum_univ_eq_sum_range (Finsupp.mapDomain Fin.val d) N]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (Finsupp.mapDomain_apply_of_injective Fin.val_injective d i).symm
      rw [hmap]
      calc
        ∑ i ∈ Finset.range N, Finsupp.mapDomain Fin.val d i
            = ∑ i ∈ Finset.range N, T.content i := by
              refine Finset.sum_congr rfl fun i _ ↦ (congrFun hT i).symm
        _ = μ.card := SemistandardYoungTableau.sum_content_eq_card fun c hc ↦
              bounded_of_diagramKostka_content hT ((YoungDiagram.mem_cells _).mp hc)
    have hsum_μ : ∑ i : Fin N, μ.rowLen i = μ.card := by
      rw [Fin.sum_univ_eq_sum_range, YoungDiagram.card_eq_sum_range_rowLen μ hμ]
    have hsum_real : ∑ i : Fin N, x i = ∑ i : Fin N, y i := by
      change ∑ i : Fin N, (d i : ℝ) = ∑ i : Fin N, (μ.rowLen i : ℝ)
      exact_mod_cast hsum_nat.trans hsum_μ.symm
    rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
      TauCeti.weaklySubmajorizedBy_iff]
    refine ⟨fun k ↦ ?_, hsum_real⟩
    have hle_k : ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val d' i ≤ (μ.rowLens.take k).sum := by
      by_contra hlt
      exact hne' (TauCeti.coeff_diagramSchurPoly_eq_zero_of_sum_lt (Nat.lt_of_not_le hlt))
    have hdec_x : TauCeti.decSort x = fun i : Fin N ↦ (d' i : ℝ) := by
      rw [TauCeti.decSort_eq_comp_sortDesc]
      ext i
      simp [x, σ, hd'_apply]
    have hdec_y : TauCeti.decSort y = y := TauCeti.decSort_eq_self_of_antitone hy_anti
    rw [hdec_x, hdec_y, hd'_map]
    dsimp only [y]
    rw [TauCeti.prefixSum_eq_sum_range k
        (fun i : ℕ ↦ ((Finsupp.mapDomain Fin.val d' i : ℕ) : ℝ)),
      TauCeti.prefixSum_eq_sum_range k (fun i : ℕ ↦ (μ.rowLen i : ℝ))]
    have hnat_min :
        ∑ i ∈ Finset.range (min k N), Finsupp.mapDomain Fin.val d' i ≤
          ∑ i ∈ Finset.range (min k N), μ.rowLen i := by
      have hsub_d' : ∑ i ∈ Finset.range (min k N), Finsupp.mapDomain Fin.val d' i ≤
          ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val d' i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (min_le_left k N))
      have htake : (μ.rowLens.take k).sum = ∑ i ∈ Finset.range k, μ.rowLen i := by
        rw [YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
          YoungDiagram.sum_range_rowLen_eq_card_filter_fst]
      have htail :
          ∑ i ∈ Finset.range k, μ.rowLen i = ∑ i ∈ Finset.range (min k N), μ.rowLen i := by
        rcases le_or_gt k N with hk | hk
        · rw [min_eq_left hk]
        · rw [min_eq_right hk.le,
            ← YoungDiagram.card_eq_sum_range_rowLen μ (hμ.trans hk.le),
            ← YoungDiagram.card_eq_sum_range_rowLen μ hμ]
      omega
    exact_mod_cast hnat_min
  · intro hmaj
    have hmaj' : TauCeti.MajorizedBy (fun i : Fin N ↦ (d' i : ℝ)) y := by
      have hcomp : (fun i : Fin N ↦ (d' i : ℝ)) = x ∘ σ := by
        ext i
        simp [x, hd'_apply]
      rw [hcomp]
      exact hmaj.comp_perm_left σ
    let ν : YoungDiagram := YoungDiagram.ofRowLensFin d' hd'_anti
    have hν_row : ∀ i : ℕ, ν.rowLen i = Finsupp.mapDomain Fin.val d' i := fun i ↦ by
      by_cases hi : i < N
      · rw [YoungDiagram.rowLen_ofRowLensFin d' hd'_anti ⟨i, hi⟩]
        exact (Finsupp.mapDomain_apply_of_injective Fin.val_injective d' (⟨i, hi⟩ : Fin N)).symm
      · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le d' hd'_anti (Nat.not_lt.mp hi)]
        refine (Finsupp.mapDomain_of_notMem_range _ _ ?_).symm
        rintro ⟨j, hj⟩
        exact hi (hj ▸ j.isLt)
    have hcard_eq : μ.card = ν.card := by
      have hν_card : ν.card = ∑ i : Fin N, d' i := YoungDiagram.card_ofRowLensFin d' hd'_anti
      have hμ_card : μ.card = ∑ i : Fin N, μ.rowLen i := by
        rw [Fin.sum_univ_eq_sum_range, YoungDiagram.card_eq_sum_range_rowLen μ hμ]
      have hsum_eq : ∑ i : Fin N, (d' i : ℝ) = ∑ i : Fin N, (μ.rowLen i : ℝ) := hmaj'.sum_eq
      have hsum_nat : ∑ i : Fin N, d' i = ∑ i : Fin N, μ.rowLen i := by exact_mod_cast hsum_eq
      omega
    have hdom : μ.Dominates ν := by
      rw [YoungDiagram.dominates_iff]
      intro k
      have hsub := TauCeti.weaklySubmajorizedBy_def.mp hmaj'.weaklySubmajorizedBy k
      rw [TauCeti.decSort_eq_self_of_antitone hx'_anti,
        TauCeti.decSort_eq_self_of_antitone hy_anti, hd'_map] at hsub
      dsimp only [y] at hsub
      rw [TauCeti.prefixSum_eq_sum_range k
          (fun i : ℕ ↦ ((Finsupp.mapDomain Fin.val d' i : ℕ) : ℝ)),
        TauCeti.prefixSum_eq_sum_range k (fun i : ℕ ↦ (μ.rowLen i : ℝ))] at hsub
      have hnat :
          ∑ i ∈ Finset.range (min k N), Finsupp.mapDomain Fin.val d' i ≤
            ∑ i ∈ Finset.range (min k N), μ.rowLen i := by
        exact_mod_cast hsub
      have hν_sum :
          ∑ i ∈ Finset.range k, ν.rowLen i =
            ∑ i ∈ Finset.range (min k N), Finsupp.mapDomain Fin.val d' i := by
        rcases le_or_gt k N with hk | hk
        · rw [min_eq_left hk]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hν_row i]
        · rw [min_eq_right hk.le, ← YoungDiagram.card_eq_sum_range_rowLen ν
              ((YoungDiagram.colLen_zero_ofRowLensFin_le d' hd'_anti).trans hk.le),
            YoungDiagram.card_ofRowLensFin d' hd'_anti,
            ← Fin.sum_univ_eq_sum_range (Finsupp.mapDomain Fin.val d') N]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (Finsupp.mapDomain_apply_of_injective Fin.val_injective d' i).symm
      have hμ_sum : ∑ i ∈ Finset.range (min k N), μ.rowLen i ≤ ∑ i ∈ Finset.range k, μ.rowLen i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (min_le_left k N))
      omega
    have hpos : 0 < TauCeti.diagramKostkaNumber μ ν.rowLen :=
      TauCeti.diagramKostkaNumber_pos_of_dominates hcard_eq hdom
    have hrow_eq : ν.rowLen = ⇑(Finsupp.mapDomain Fin.val d') := funext hν_row
    rw [mem_support_iff, ← hsymm_coeff, TauCeti.coeff_diagramSchurPoly, ← hrow_eq]
    exact Nat.cast_ne_zero.mpr hpos.ne'

/-- **Newton polytope of a Schur polynomial (Rado's permutohedron theorem).** For `μ.colLen 0 ≤ N`
and `[CharZero R]`, the Newton polytope of `TauCeti.diagramSchurPoly N R μ` equals the convex hull
of the permutation orbit of `(μ.rowLen 0, …, μ.rowLen (N - 1))`. -/
theorem newtonPolytope_diagramSchurPoly {N : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ N) :
    (TauCeti.diagramSchurPoly N R μ).newtonPolytope =
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin N) ↦ fun i ↦ (μ.rowLen (σ i) : ℝ)) := by
  refine Set.Subset.antisymm ?_ ?_
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro x ⟨d, hd, rfl⟩
    have hmaj := (mem_support_diagramSchurPoly_iff (R := R) hμ).mp hd
    exact TauCeti.majorizedBy_iff_mem_convexHull_perm.mp hmaj
  · refine convexHull_min ?_ (convex_newtonPolytope _)
    rintro x ⟨σ, rfl⟩
    let d : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ μ.rowLen (σ i)
    have hmaj : TauCeti.MajorizedBy (fun i ↦ (d i : ℝ)) (fun i ↦ (μ.rowLen i : ℝ)) := by
      have hrefl : TauCeti.MajorizedBy (fun i : Fin N ↦ (μ.rowLen i : ℝ))
          (fun i : Fin N ↦ (μ.rowLen i : ℝ)) := TauCeti.MajorizedBy.refl _
      have heq : (fun i : Fin N ↦ (d i : ℝ)) = (fun i : Fin N ↦ (μ.rowLen i : ℝ)) ∘ σ := by
        ext i
        simp [d]
      rw [heq]
      exact hrefl.comp_perm_left σ
    have hd : d ∈ (TauCeti.diagramSchurPoly N R μ).support :=
      (mem_support_diagramSchurPoly_iff (R := R) hμ).mpr hmaj
    have hx : (fun i : Fin N ↦ (μ.rowLen (σ i) : ℝ)) = exponentCast d := by
      ext i
      simp [d]
    dsimp only
    rw [hx]
    exact exponentCast_mem_newtonPolytope hd

/-- **Rado's theorem for Schur Newton polytopes.** For `μ.colLen 0 ≤ N` and `[CharZero R]`, a
point `x : Fin N → ℝ` lies in `(TauCeti.diagramSchurPoly N R μ).newtonPolytope` if and only if
`x` is majorized by `(μ.rowLen 0, …, μ.rowLen (N - 1))`. -/
theorem mem_newtonPolytope_diagramSchurPoly_iff {N : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ N) {x : Fin N → ℝ} :
    x ∈ (TauCeti.diagramSchurPoly N R μ).newtonPolytope ↔
      TauCeti.MajorizedBy x (fun i ↦ (μ.rowLen i : ℝ)) := by
  rw [newtonPolytope_diagramSchurPoly hμ]
  exact (TauCeti.majorizedBy_iff_mem_convexHull_perm (a := x)
    (b := fun i : Fin N ↦ (μ.rowLen i : ℝ))).symm

/-- **Schur polynomials have saturated Newton polytopes.** For `μ.colLen 0 ≤ N` and `[CharZero R]`,
`TauCeti.diagramSchurPoly N R μ` satisfies `MvPolynomial.HasSaturatedNewtonPolytope`. -/
theorem hasSaturatedNewtonPolytope_diagramSchurPoly {N : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ N) :
    (TauCeti.diagramSchurPoly N R μ).HasSaturatedNewtonPolytope := by
  rw [hasSaturatedNewtonPolytope_iff_forall_finsupp]
  intro d hd
  rw [mem_newtonPolytope_diagramSchurPoly_iff hμ] at hd
  exact (mem_support_diagramSchurPoly_iff hμ).mpr hd

/-- **Newton polytope containment for Schur polynomials.** For diagrams `lam, μ` with at most `N`
rows, `Newt(s_λ) ⊆ Newt(s_μ)` if and only if `lam.card = μ.card` and `μ` dominates `lam`. -/
theorem newtonPolytope_diagramSchurPoly_subset_iff {N : ℕ} {lam μ : YoungDiagram}
    (hlam : lam.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ N) :
    (TauCeti.diagramSchurPoly N R lam).newtonPolytope ⊆
        (TauCeti.diagramSchurPoly N R μ).newtonPolytope ↔
      lam.card = μ.card ∧ μ.Dominates lam := by
  constructor
  · intro hsub
    have hmem : (fun i : Fin N ↦ (lam.rowLen i : ℝ)) ∈
        (TauCeti.diagramSchurPoly N R lam).newtonPolytope :=
      (mem_newtonPolytope_diagramSchurPoly_iff hlam).mpr (TauCeti.MajorizedBy.refl _)
    have hmaj := (mem_newtonPolytope_diagramSchurPoly_iff hμ).mp (hsub hmem)
    have hsum_nat : ∑ i : Fin N, lam.rowLen i = ∑ i : Fin N, μ.rowLen i := by
      exact_mod_cast hmaj.sum_eq
    have hcard_eq : lam.card = μ.card := by
      rw [YoungDiagram.card_eq_sum_range_rowLen lam hlam,
        YoungDiagram.card_eq_sum_range_rowLen μ hμ,
        ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
      exact hsum_nat
    have hlam_anti : Antitone (fun i : Fin N ↦ (lam.rowLen i : ℝ)) :=
      fun _ _ h ↦ Nat.cast_le.mpr (lam.rowLen_anti _ _ h)
    have hμ_anti : Antitone (fun i : Fin N ↦ (μ.rowLen i : ℝ)) :=
      fun _ _ h ↦ Nat.cast_le.mpr (μ.rowLen_anti _ _ h)
    refine ⟨hcard_eq, YoungDiagram.dominates_iff.mpr fun k ↦ ?_⟩
    rcases le_or_gt k N with hk | hk
    · have hps := TauCeti.weaklySubmajorizedBy_def.mp hmaj.weaklySubmajorizedBy k
      change TauCeti.prefixSum k (TauCeti.decSort fun i : Fin N ↦ (lam.rowLen i : ℝ)) ≤
          TauCeti.prefixSum k (TauCeti.decSort fun i : Fin N ↦ (μ.rowLen i : ℝ)) at hps
      rw [TauCeti.decSort_eq_self_of_antitone hlam_anti,
        TauCeti.decSort_eq_self_of_antitone hμ_anti,
        TauCeti.prefixSum_eq_sum_range k (fun i : ℕ ↦ (lam.rowLen i : ℝ)),
        TauCeti.prefixSum_eq_sum_range k (fun i : ℕ ↦ (μ.rowLen i : ℝ)),
        min_eq_left hk] at hps
      exact_mod_cast hps
    · rw [← YoungDiagram.card_eq_sum_range_rowLen lam (hlam.trans hk.le),
        ← YoungDiagram.card_eq_sum_range_rowLen μ (hμ.trans hk.le), hcard_eq]
  · rintro ⟨hcard, hdom⟩ x hx
    rw [mem_newtonPolytope_diagramSchurPoly_iff hlam] at hx
    rw [mem_newtonPolytope_diagramSchurPoly_iff hμ]
    exact hx.trans (majorizedBy_of_rowLen_dominates hlam hμ hcard hdom)

/-- **Support containment for Schur polynomials.** For diagrams `lam, μ` with at most `N` rows,
`supp(s_λ) ⊆ supp(s_μ)` if and only if `lam.card = μ.card` and `μ` dominates `lam`. -/
theorem support_diagramSchurPoly_subset_iff {N : ℕ} {lam μ : YoungDiagram}
    (hlam : lam.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ N) :
    (TauCeti.diagramSchurPoly N R lam).support ⊆
        (TauCeti.diagramSchurPoly N R μ).support ↔
      lam.card = μ.card ∧ μ.Dominates lam := by
  constructor
  · intro hsub
    exact (newtonPolytope_diagramSchurPoly_subset_iff (R := R) hlam hμ).mp
      (newtonPolytope_mono_of_support_subset hsub)
  · rintro ⟨hcard, hdom⟩ d hd
    have hmaj := (mem_support_diagramSchurPoly_iff (R := R) hlam).mp hd
    exact (mem_support_diagramSchurPoly_iff (R := R) hμ).mpr
      (hmaj.trans (majorizedBy_of_rowLen_dominates hlam hμ hcard hdom))

end SchurPolytope

/-! ### Part 1c: Non-degenerate and separating SNP witnesses -/

section SNPThermalWitnesses

/-- **Separating non-SNP witness:** `X₀² + X₁² ∈ ℤ[X₀, X₁]` does not have a saturated Newton
polytope, since `(1, 1)` is the midpoint of `(2, 0)` and `(0, 2)` in `Newt(X₀² + X₁²)` yet does
not belong to its exponent support. -/
theorem not_hasSaturatedNewtonPolytope_X_sq_add_X_sq :
    ¬ (X (0 : Fin 2) ^ 2 +
        X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℤ).HasSaturatedNewtonPolytope := by
  intro hSNP
  let f : MvPolynomial (Fin 2) ℤ := X 0 ^ 2 + X 1 ^ 2
  have hne01 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single (1 : Fin 2) 2 := by
    intro h
    have h0 := Finsupp.ext_iff.mp h 0
    simp at h0
  have h0_supp : Finsupp.single (0 : Fin 2) 2 ∈ f.support := by
    rw [mem_support_iff]
    simp [f, coeff_X_pow, hne01]
  have h1_supp : Finsupp.single (1 : Fin 2) 2 ∈ f.support := by
    rw [mem_support_iff]
    simp [f, coeff_X_pow, hne01.symm]
  have hmid : (fun _ : Fin 2 ↦ ((1 : ℤ) : ℝ)) ∈ f.newtonPolytope := by
    have hconv := (convex_newtonPolytope f)
      (exponentCast_mem_newtonPolytope h0_supp)
      (exponentCast_mem_newtonPolytope h1_supp)
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    convert hconv using 1
    ext i
    fin_cases i <;> simp
  have hmem := hSNP.mem_exponentSupport_of_mem_newtonPolytope hmid
  rcases mem_exponentSupport_iff.mp hmem with ⟨u, hu, hu_eq⟩
  have hu0 : u 0 = 1 := by
    have := congrFun hu_eq 0
    norm_num [exponentCast_apply] at this
    exact_mod_cast this
  have hu1 : u 1 = 1 := by
    have := congrFun hu_eq 1
    norm_num [exponentCast_apply] at this
    exact_mod_cast this
  have hne_u0 : u ≠ Finsupp.single (0 : Fin 2) 2 := fun h ↦ by
    have := Finsupp.ext_iff.mp h 1
    simp [hu1] at this
  have hne_u1 : u ≠ Finsupp.single (1 : Fin 2) 2 := fun h ↦ by
    have := Finsupp.ext_iff.mp h 0
    simp [hu0] at this
  rw [mem_support_iff] at hu
  simp [coeff_X_pow, hne_u0, hne_u1] at hu

/-- **Non-degenerate positive SNP witness for Schur polynomials:** the diagram `(2, 1)` in 3
variables (`Fin 3`) is nonempty with 3 cells and yields a Schur polynomial over `ℤ` whose Newton
polytope is saturated. -/
theorem exists_diagramSchurPoly_hasSaturatedNewtonPolytope :
    ∃ μ : YoungDiagram,
      μ.card = 3 ∧ μ.colLen 0 ≤ 3 ∧
        (TauCeti.diagramSchurPoly 3 ℤ μ).HasSaturatedNewtonPolytope := by
  let f : Fin 3 → ℕ := ![2, 1, 0]
  have hf : Antitone f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f]
  let μ : YoungDiagram := YoungDiagram.ofRowLensFin f hf
  have hcard : μ.card = 3 := by
    rw [YoungDiagram.card_ofRowLensFin f hf, Fin.sum_univ_three]
    rfl
  have hcol : μ.colLen 0 ≤ 3 := YoungDiagram.colLen_zero_ofRowLensFin_le f hf
  exact ⟨μ, hcard, hcol, hasSaturatedNewtonPolytope_diagramSchurPoly hcol⟩

end SNPThermalWitnesses

end MvPolynomial

/-! ### Part 2: Row-wise addition of Young diagrams and SSYT column-splitting -/

namespace YoungDiagram

section RowAddition

private theorem rowAdd_anti (μ ν : YoungDiagram) :
    Antitone (fun i : Fin (max (μ.colLen 0) (ν.colLen 0)) ↦ μ.rowLen i + ν.rowLen i) :=
  fun _ _ h ↦ add_le_add (μ.rowLen_anti _ _ h) (ν.rowLen_anti _ _ h)

/-- **Row-wise addition** of two Young diagrams `μ` and `ν`: the Young diagram whose `i`-th row
has length `μ.rowLen i + ν.rowLen i`. -/
def rowAdd (μ ν : YoungDiagram) : YoungDiagram :=
  ofRowLensFin (fun i : Fin (max (μ.colLen 0) (ν.colLen 0)) ↦ μ.rowLen i + ν.rowLen i)
    (rowAdd_anti μ ν)

/-- Explicit `ofRowLensFin` formula for `YoungDiagram.rowAdd`. -/
theorem rowAdd_def (μ ν : YoungDiagram) :
    μ.rowAdd ν =
      ofRowLensFin (fun i : Fin (max (μ.colLen 0) (ν.colLen 0)) ↦ μ.rowLen i + ν.rowLen i)
        (fun _ _ h ↦ add_le_add (μ.rowLen_anti _ _ h) (ν.rowLen_anti _ _ h)) := by
  rw [rowAdd]

/-- Each row `i` of `μ.rowAdd ν` has length `μ.rowLen i + ν.rowLen i`. -/
@[simp]
theorem rowLen_rowAdd (μ ν : YoungDiagram) (i : ℕ) :
    (μ.rowAdd ν).rowLen i = μ.rowLen i + ν.rowLen i := by
  rw [rowAdd]
  by_cases hi : i < max (μ.colLen 0) (ν.colLen 0)
  · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · have hi_ge : max (μ.colLen 0) (ν.colLen 0) ≤ i := Nat.not_lt.mp hi
    rw [rowLen_ofRowLensFin_eq_zero_of_le _ (rowAdd_anti μ ν) hi_ge,
      rowLen_eq_zero_iff.mpr ((le_max_left _ _).trans hi_ge),
      rowLen_eq_zero_iff.mpr ((le_max_right _ _).trans hi_ge)]

/-- Cell membership in `μ.rowAdd ν`. -/
theorem mem_rowAdd_iff {μ ν : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ μ.rowAdd ν ↔ c.2 < μ.rowLen c.1 + ν.rowLen c.1 := by
  rw [mem_iff_lt_rowLen, rowLen_rowAdd]

/-- The first column length of `μ.rowAdd ν` equals `max (μ.colLen 0) (ν.colLen 0)`. -/
theorem colLen_zero_rowAdd (μ ν : YoungDiagram) :
    (μ.rowAdd ν).colLen 0 = max (μ.colLen 0) (ν.colLen 0) := by
  refine eq_of_forall_lt_iff fun i ↦ ?_
  rw [← mem_iff_lt_colLen, mem_rowAdd_iff, lt_max_iff, ← mem_iff_lt_colLen,
    ← mem_iff_lt_colLen, mem_iff_lt_rowLen, mem_iff_lt_rowLen]
  dsimp only
  omega

/-- The cell count of `μ.rowAdd ν` is `μ.card + ν.card`. -/
@[simp]
theorem card_rowAdd (μ ν : YoungDiagram) : (μ.rowAdd ν).card = μ.card + ν.card := by
  rw [card_eq_sum_range_rowLen (μ.rowAdd ν) (colLen_zero_rowAdd μ ν).le,
    card_eq_sum_range_rowLen μ (le_max_left _ _),
    card_eq_sum_range_rowLen ν (le_max_right _ _),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ rowLen_rowAdd μ ν i

/-- Row-wise addition of Young diagrams is commutative. -/
theorem rowAdd_comm (μ ν : YoungDiagram) : μ.rowAdd ν = ν.rowAdd μ :=
  rowLen_injective (funext fun i ↦ by simp [add_comm])

/-- Row-wise addition of Young diagrams is associative. -/
theorem rowAdd_assoc (μ ν ξ : YoungDiagram) :
    (μ.rowAdd ν).rowAdd ξ = μ.rowAdd (ν.rowAdd ξ) :=
  rowLen_injective (funext fun i ↦ by simp [add_assoc])

/-- The empty Young diagram is a right identity for `YoungDiagram.rowAdd`. -/
@[simp]
theorem rowAdd_bot (μ : YoungDiagram) : μ.rowAdd ⊥ = μ :=
  rowLen_injective (funext fun i ↦ by simp)

/-- The empty Young diagram is a left identity for `YoungDiagram.rowAdd`. -/
@[simp]
theorem bot_rowAdd (μ : YoungDiagram) : (⊥ : YoungDiagram).rowAdd μ = μ :=
  rowLen_injective (funext fun i ↦ by simp)

private theorem rowNSmul_anti (k : ℕ) (μ : YoungDiagram) :
    Antitone (fun i : Fin (μ.colLen 0) ↦ k * μ.rowLen i) :=
  fun _ _ h ↦ Nat.mul_le_mul_left k (μ.rowLen_anti _ _ h)

/-- **Row-wise scalar multiplication** of a Young diagram `μ` by `k : ℕ`: multiplies every row
length by `k`. -/
def rowNSmul (k : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  ofRowLensFin (fun i : Fin (μ.colLen 0) ↦ k * μ.rowLen i) (rowNSmul_anti k μ)

/-- Explicit `ofRowLensFin` formula for `YoungDiagram.rowNSmul`. -/
theorem rowNSmul_def (k : ℕ) (μ : YoungDiagram) :
    rowNSmul k μ =
      ofRowLensFin (fun i : Fin (μ.colLen 0) ↦ k * μ.rowLen i)
        (fun _ _ h ↦ Nat.mul_le_mul_left k (μ.rowLen_anti _ _ h)) := by
  rw [rowNSmul]

/-- Each row `i` of `rowNSmul k μ` has length `k * μ.rowLen i`. -/
@[simp]
theorem rowLen_rowNSmul (k : ℕ) (μ : YoungDiagram) (i : ℕ) :
    (rowNSmul k μ).rowLen i = k * μ.rowLen i := by
  rw [rowNSmul]
  by_cases hi : i < μ.colLen 0
  · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · have hi_ge : μ.colLen 0 ≤ i := Nat.not_lt.mp hi
    rw [rowLen_ofRowLensFin_eq_zero_of_le _ (rowNSmul_anti k μ) hi_ge,
      rowLen_eq_zero_iff.mpr hi_ge, mul_zero]

/-- `rowNSmul k μ` has at most `μ.colLen 0` rows. -/
theorem colLen_zero_rowNSmul_le (k : ℕ) (μ : YoungDiagram) :
    (rowNSmul k μ).colLen 0 ≤ μ.colLen 0 := by
  rw [rowNSmul]
  exact colLen_zero_ofRowLensFin_le _ _

/-- The cell count of `rowNSmul k μ` is `k * μ.card`. -/
@[simp]
theorem card_rowNSmul (k : ℕ) (μ : YoungDiagram) : (rowNSmul k μ).card = k * μ.card := by
  rw [card_eq_sum_range_rowLen (rowNSmul k μ) (colLen_zero_rowNSmul_le k μ),
    card_eq_sum_range_rowLen μ le_rfl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ rowLen_rowNSmul k μ i

/-- Scaling a Young diagram by `0` gives the empty diagram `⊥`. -/
@[simp]
theorem rowNSmul_zero (μ : YoungDiagram) : rowNSmul 0 μ = ⊥ :=
  rowLen_injective (funext fun i ↦ by simp)

/-- Scaling a Young diagram by `1` leaves it unchanged. -/
@[simp]
theorem rowNSmul_one (μ : YoungDiagram) : rowNSmul 1 μ = μ :=
  rowLen_injective (funext fun i ↦ by simp)

/-- Scaling the empty Young diagram gives `⊥`. -/
@[simp]
theorem rowNSmul_bot (k : ℕ) : rowNSmul k ⊥ = ⊥ :=
  rowLen_injective (funext fun i ↦ by simp)

/-- Successor recurrence for `YoungDiagram.rowNSmul`. -/
theorem rowNSmul_succ (k : ℕ) (μ : YoungDiagram) :
    rowNSmul (k + 1) μ = (rowNSmul k μ).rowAdd μ :=
  rowLen_injective (funext fun i ↦ by simp [Nat.succ_mul])

/-- Additivity of `YoungDiagram.rowNSmul` in the scalar factor. -/
theorem rowNSmul_add (a b : ℕ) (μ : YoungDiagram) :
    rowNSmul (a + b) μ = (rowNSmul a μ).rowAdd (rowNSmul b μ) :=
  rowLen_injective (funext fun i ↦ by simp [add_mul])

/-- **Row-wise finite sum** of a `Fin t`-indexed family of Young diagrams. -/
def rowSumFin : {t : ℕ} → (Fin t → YoungDiagram) → YoungDiagram
  | 0, _ => ⊥
  | _ + 1, f => (f 0).rowAdd (rowSumFin fun i ↦ f i.succ)

/-- The row-wise sum of an empty family of Young diagrams is `⊥`. -/
@[simp]
theorem rowSumFin_zero (f : Fin 0 → YoungDiagram) : rowSumFin f = ⊥ := by
  rw [rowSumFin]

/-- Successor recurrence splitting off the `0`-th summand of `YoungDiagram.rowSumFin`. -/
theorem rowSumFin_succ {t : ℕ} (f : Fin (t + 1) → YoungDiagram) :
    rowSumFin f = (f 0).rowAdd (rowSumFin fun i ↦ f i.succ) := by
  rw [rowSumFin]

/-- Each row `i` of `rowSumFin f` has length `∑ j, (f j).rowLen i`. -/
@[simp]
theorem rowLen_rowSumFin :
    ∀ {t : ℕ} (f : Fin t → YoungDiagram) (i : ℕ),
      (rowSumFin f).rowLen i = ∑ j : Fin t, (f j).rowLen i
  | 0, _, _ => by simp
  | _ + 1, f, i => by
    rw [rowSumFin_succ, rowLen_rowAdd, rowLen_rowSumFin (fun k ↦ f k.succ) i, Fin.sum_univ_succ]

/-- The first column length of `rowSumFin f` is the supremum of the summand column lengths. -/
theorem colLen_zero_rowSumFin :
    ∀ {t : ℕ} (f : Fin t → YoungDiagram),
      (rowSumFin f).colLen 0 = Finset.univ.sup fun j ↦ (f j).colLen 0
  | 0, _ => by simp
  | _ + 1, f => by
    rw [rowSumFin_succ, colLen_zero_rowAdd, colLen_zero_rowSumFin (fun k ↦ f k.succ),
      Fin.univ_succ, Finset.sup_cons, Finset.sup_map]
    rfl

/-- If every summand `f j` has at most `N` rows, then `rowSumFin f` has at most `N` rows. -/
theorem colLen_zero_rowSumFin_le {t : ℕ} (f : Fin t → YoungDiagram) {N : ℕ}
    (hf : ∀ j, (f j).colLen 0 ≤ N) : (rowSumFin f).colLen 0 ≤ N := by
  rw [colLen_zero_rowSumFin]
  exact Finset.sup_le fun j _ ↦ hf j

/-- The cell count of `rowSumFin f` equals `∑ j, (f j).card`. -/
@[simp]
theorem card_rowSumFin :
    ∀ {t : ℕ} (f : Fin t → YoungDiagram), (rowSumFin f).card = ∑ j : Fin t, (f j).card
  | 0, _ => by simp
  | _ + 1, f => by
    rw [rowSumFin_succ, card_rowAdd, card_rowSumFin (fun k ↦ f k.succ), Fin.sum_univ_succ]

/-- The row-wise sum of a constant family `fun _ : Fin t ↦ μ` equals `rowNSmul t μ`. -/
theorem rowSumFin_const (t : ℕ) (μ : YoungDiagram) :
    rowSumFin (fun _ : Fin t ↦ μ) = rowNSmul t μ :=
  rowLen_injective (funext fun i ↦ by simp)

end RowAddition

section SSYTDecomp

private def splitColLeft (μ ν : YoungDiagram) (c : ℕ) : ℕ :=
  c + ν.rowLen (μ.colLen c)

private def splitColRight (μ ν : YoungDiagram) (c : ℕ) : ℕ :=
  c + μ.rowLen (ν.colLen c - 1)

private theorem colLen_rowAdd_splitColLeft (μ ν : YoungDiagram) (c : ℕ) :
    (μ.rowAdd ν).colLen (splitColLeft μ ν c) = μ.colLen c := by
  refine eq_of_forall_lt_iff fun i ↦ ?_
  rw [← mem_iff_lt_colLen, mem_rowAdd_iff]
  dsimp only [splitColLeft]
  constructor
  · intro hi
    by_contra hnot
    have hle : μ.colLen c ≤ i := Nat.not_lt.mp hnot
    have h1 : μ.rowLen i ≤ c := Nat.not_lt.mp fun hlt ↦
      hle.not_gt (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hlt))
    have h2 : ν.rowLen i ≤ ν.rowLen (μ.colLen c) := ν.rowLen_anti _ _ hle
    omega
  · intro hi
    have h1 : c < μ.rowLen i := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hi)
    have h2 : ν.rowLen (μ.colLen c) ≤ ν.rowLen i := ν.rowLen_anti _ _ hi.le
    omega

private theorem colLen_rowAdd_splitColRight (μ ν : YoungDiagram) (c : ℕ) :
    (μ.rowAdd ν).colLen (splitColRight μ ν c) = ν.colLen c := by
  refine eq_of_forall_lt_iff fun i ↦ ?_
  rw [← mem_iff_lt_colLen, mem_rowAdd_iff]
  dsimp only [splitColRight]
  constructor
  · intro hi
    by_contra hnot
    have hle : ν.colLen c ≤ i := Nat.not_lt.mp hnot
    have h1 : ν.rowLen i ≤ c := Nat.not_lt.mp fun hlt ↦
      hle.not_gt (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hlt))
    have h2 : μ.rowLen i ≤ μ.rowLen (ν.colLen c - 1) := μ.rowLen_anti _ _ (by omega)
    omega
  · intro hi
    have h1 : c < ν.rowLen i := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hi)
    have h2 : μ.rowLen (ν.colLen c - 1) ≤ μ.rowLen i := μ.rowLen_anti _ _ (by omega)
    omega

private theorem strictMono_splitColLeft (μ ν : YoungDiagram) :
    StrictMono (splitColLeft μ ν) := by
  intro a b hab
  have hcol : μ.colLen b ≤ μ.colLen a := μ.colLen_anti a b hab.le
  have hrow : ν.rowLen (μ.colLen a) ≤ ν.rowLen (μ.colLen b) := ν.rowLen_anti _ _ hcol
  dsimp only [splitColLeft]
  omega

private theorem strictMono_splitColRight (μ ν : YoungDiagram) :
    StrictMono (splitColRight μ ν) := by
  intro a b hab
  have hcol : ν.colLen b - 1 ≤ ν.colLen a - 1 :=
    Nat.sub_le_sub_right (ν.colLen_anti a b hab.le) 1
  have hrow : μ.rowLen (ν.colLen a - 1) ≤ μ.rowLen (ν.colLen b - 1) := μ.rowLen_anti _ _ hcol
  dsimp only [splitColRight]
  omega

private theorem splitColLeft_lt_rowLen_rowAdd {μ ν : YoungDiagram} {c : ℕ}
    (hc : c < μ.rowLen 0) : splitColLeft μ ν c < (μ.rowAdd ν).rowLen 0 := by
  rw [rowLen_rowAdd]
  have h0 : ν.rowLen (μ.colLen c) ≤ ν.rowLen 0 := ν.rowLen_anti 0 (μ.colLen c) (Nat.zero_le _)
  dsimp only [splitColLeft]
  omega

private theorem splitColRight_lt_rowLen_rowAdd {μ ν : YoungDiagram} {c : ℕ}
    (hc : c < ν.rowLen 0) : splitColRight μ ν c < (μ.rowAdd ν).rowLen 0 := by
  rw [rowLen_rowAdd]
  have h0 : μ.rowLen (ν.colLen c - 1) ≤ μ.rowLen 0 :=
    μ.rowLen_anti 0 (ν.colLen c - 1) (Nat.zero_le _)
  dsimp only [splitColRight]
  omega

private theorem splitColLeft_ne_splitColRight {μ ν : YoungDiagram} {c₁ c₂ : ℕ}
    (hc₁ : c₁ < μ.rowLen 0) (hc₂ : c₂ < ν.rowLen 0) :
    splitColLeft μ ν c₁ ≠ splitColRight μ ν c₂ := by
  have hcol₁ : 0 < μ.colLen c₁ := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hc₁)
  have hcol₂ : 0 < ν.colLen c₂ := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hc₂)
  dsimp only [splitColLeft, splitColRight]
  rcases lt_or_ge (μ.colLen c₁) (ν.colLen c₂) with hlt | hge
  · have h1 : c₂ < ν.rowLen (μ.colLen c₁) := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hlt)
    have h2 : μ.rowLen (ν.colLen c₂ - 1) ≤ μ.rowLen (μ.colLen c₁) :=
      μ.rowLen_anti _ _ (by omega)
    have h3 : μ.rowLen (μ.colLen c₁) ≤ c₁ := Nat.not_lt.mp fun h ↦
      (lt_irrefl (μ.colLen c₁)) (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr h))
    omega
  · have h1 : c₁ < μ.rowLen (ν.colLen c₂ - 1) :=
      mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega))
    have h2 : ν.rowLen (μ.colLen c₁) ≤ ν.rowLen (ν.colLen c₂) := ν.rowLen_anti _ _ hge
    have h3 : ν.rowLen (ν.colLen c₂) ≤ c₂ := Nat.not_lt.mp fun h ↦
      (lt_irrefl (ν.colLen c₂)) (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr h))
    omega

private theorem splitCol_union_eq_range (μ ν : YoungDiagram) :
    ((Finset.range (μ.rowLen 0)).image (splitColLeft μ ν)) ∪
        ((Finset.range (ν.rowLen 0)).image (splitColRight μ ν)) =
      Finset.range ((μ.rowAdd ν).rowLen 0) := by
  have hdisj : Disjoint ((Finset.range (μ.rowLen 0)).image (splitColLeft μ ν))
      ((Finset.range (ν.rowLen 0)).image (splitColRight μ ν)) := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hj₁
    obtain ⟨c₂, hc₂, hj₂'⟩ := Finset.mem_image.mp hj₂
    exact splitColLeft_ne_splitColRight (Finset.mem_range.mp hc₁)
      (Finset.mem_range.mp hc₂) hj₂'.symm
  have hsub : ((Finset.range (μ.rowLen 0)).image (splitColLeft μ ν)) ∪
      ((Finset.range (ν.rowLen 0)).image (splitColRight μ ν)) ⊆
      Finset.range ((μ.rowAdd ν).rowLen 0) := by
    intro j hj
    rcases Finset.mem_union.mp hj with hj₁ | hj₂
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj₁
      exact Finset.mem_range.mpr (splitColLeft_lt_rowLen_rowAdd (Finset.mem_range.mp hc))
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj₂
      exact Finset.mem_range.mpr (splitColRight_lt_rowLen_rowAdd (Finset.mem_range.mp hc))
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (strictMono_splitColLeft μ ν).injective,
    Finset.card_image_of_injective _ (strictMono_splitColRight μ ν).injective,
    Finset.card_range, Finset.card_range, Finset.card_range, rowLen_rowAdd]

private def pullbackSSYTLeft {μ ν : YoungDiagram}
    (T : SemistandardYoungTableau (μ.rowAdd ν)) : SemistandardYoungTableau μ where
  entry i c := if (i, c) ∈ μ then T i (splitColLeft μ ν c) else 0
  row_weak' {i c₁ c₂} hc hcell := by
    have hcell₁ : (i, c₁) ∈ μ := μ.up_left_mem le_rfl hc.le hcell
    have hcell' : (i, splitColLeft μ ν c₂) ∈ μ.rowAdd ν := by
      rw [mem_iff_lt_colLen, colLen_rowAdd_splitColLeft, ← mem_iff_lt_colLen]
      exact hcell
    rw [ite_eq_left hcell₁, ite_eq_left hcell]
    exact T.row_weak (strictMono_splitColLeft μ ν hc) hcell'
  col_strict' {i₁ i₂ c} hi hcell := by
    have hcell₁ : (i₁, c) ∈ μ := μ.up_left_mem hi.le le_rfl hcell
    have hcell' : (i₂, splitColLeft μ ν c) ∈ μ.rowAdd ν := by
      rw [mem_iff_lt_colLen, colLen_rowAdd_splitColLeft, ← mem_iff_lt_colLen]
      exact hcell
    rw [ite_eq_left hcell₁, ite_eq_left hcell]
    exact T.col_strict hi hcell'
  zeros' {i c} hnot := ite_eq_right hnot

private def pullbackSSYTRight {μ ν : YoungDiagram}
    (T : SemistandardYoungTableau (μ.rowAdd ν)) : SemistandardYoungTableau ν where
  entry i c := if (i, c) ∈ ν then T i (splitColRight μ ν c) else 0
  row_weak' {i c₁ c₂} hc hcell := by
    have hcell₁ : (i, c₁) ∈ ν := ν.up_left_mem le_rfl hc.le hcell
    have hcell' : (i, splitColRight μ ν c₂) ∈ μ.rowAdd ν := by
      rw [mem_iff_lt_colLen, colLen_rowAdd_splitColRight, ← mem_iff_lt_colLen]
      exact hcell
    rw [ite_eq_left hcell₁, ite_eq_left hcell]
    exact T.row_weak (strictMono_splitColRight μ ν hc) hcell'
  col_strict' {i₁ i₂ c} hi hcell := by
    have hcell₁ : (i₁, c) ∈ ν := ν.up_left_mem hi.le le_rfl hcell
    have hcell' : (i₂, splitColRight μ ν c) ∈ μ.rowAdd ν := by
      rw [mem_iff_lt_colLen, colLen_rowAdd_splitColRight, ← mem_iff_lt_colLen]
      exact hcell
    rw [ite_eq_left hcell₁, ite_eq_left hcell]
    exact T.col_strict hi hcell'
  zeros' {i c} hnot := ite_eq_right hnot

private theorem content_pullbackSSYT_add {μ ν : YoungDiagram}
    (T : SemistandardYoungTableau (μ.rowAdd ν)) :
    (pullbackSSYTLeft T).content + (pullbackSSYTRight T).content = T.content := by
  classical
  let φ₁ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1, splitColLeft μ ν p.2)
  let φ₂ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1, splitColRight μ ν p.2)
  have hφ₁_inj : Function.Injective φ₁ := fun ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ hab ↦ by
    obtain ⟨rfl, hsnd⟩ := Prod.mk.inj hab
    exact congrArg (i₁, ·) ((strictMono_splitColLeft μ ν).injective hsnd)
  have hφ₂_inj : Function.Injective φ₂ := fun ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ hab ↦ by
    obtain ⟨rfl, hsnd⟩ := Prod.mk.inj hab
    exact congrArg (i₁, ·) ((strictMono_splitColRight μ ν).injective hsnd)
  ext a
  rw [add_apply, SemistandardYoungTableau.content_apply,
    SemistandardYoungTableau.content_apply, SemistandardYoungTableau.content_apply]
  let F₁ := μ.cells.filter fun p ↦ pullbackSSYTLeft T p.1 p.2 = a
  let F₂ := ν.cells.filter fun p ↦ pullbackSSYTRight T p.1 p.2 = a
  let S := (μ.rowAdd ν).cells.filter fun p ↦ T p.1 p.2 = a
  let S₁ := F₁.image φ₁
  let S₂ := F₂.image φ₂
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ hj₁ hj₂
    obtain ⟨⟨i₁, c₁⟩, hc₁, heq₁⟩ := Finset.mem_image.mp hj₁
    obtain ⟨⟨i₂, c₂⟩, hc₂, heq₂⟩ := Finset.mem_image.mp hj₂
    have hm₁ : (i₁, c₁) ∈ μ := (mem_cells _).mp (Finset.mem_filter.mp hc₁).1
    have hm₂ : (i₂, c₂) ∈ ν := (mem_cells _).mp (Finset.mem_filter.mp hc₂).1
    have hlt₁ : c₁ < μ.rowLen 0 :=
      mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le i₁) le_rfl hm₁)
    have hlt₂ : c₂ < ν.rowLen 0 :=
      mem_iff_lt_rowLen.mp (ν.up_left_mem (Nat.zero_le i₂) le_rfl hm₂)
    exact splitColLeft_ne_splitColRight hlt₁ hlt₂
      ((congrArg Prod.snd heq₁).trans (congrArg Prod.snd heq₂).symm)
  have hS_eq : S = S₁ ∪ S₂ := by
    ext ⟨i, j⟩
    simp only [S, S₁, S₂, F₁, F₂, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      mem_cells]
    constructor
    · rintro ⟨hij, hTa⟩
      have hj0 : j ∈ Finset.range ((μ.rowAdd ν).rowLen 0) :=
        Finset.mem_range.mpr
          (mem_iff_lt_rowLen.mp ((μ.rowAdd ν).up_left_mem (Nat.zero_le i) le_rfl hij))
      rw [← splitCol_union_eq_range] at hj0
      rcases Finset.mem_union.mp hj0 with hj₁ | hj₂
      · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hj₁
        have hmem : (i, c) ∈ μ := by
          rw [mem_iff_lt_colLen, ← colLen_rowAdd_splitColLeft, ← mem_iff_lt_colLen]
          exact hij
        refine Or.inl ⟨(i, c), ⟨hmem, ?_⟩, rfl⟩
        change (if (i, c) ∈ μ then T i (splitColLeft μ ν c) else 0) = a
        rwa [ite_eq_left hmem]
      · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hj₂
        have hmem : (i, c) ∈ ν := by
          rw [mem_iff_lt_colLen, ← colLen_rowAdd_splitColRight, ← mem_iff_lt_colLen]
          exact hij
        refine Or.inr ⟨(i, c), ⟨hmem, ?_⟩, rfl⟩
        change (if (i, c) ∈ ν then T i (splitColRight μ ν c) else 0) = a
        rwa [ite_eq_left hmem]
    · rintro (⟨⟨i', c⟩, ⟨hm, hT1⟩, heq⟩ | ⟨⟨i', c⟩, ⟨hm, hT2⟩, heq⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hij : (i', splitColLeft μ ν c) ∈ μ.rowAdd ν := by
          rw [mem_iff_lt_colLen, colLen_rowAdd_splitColLeft, ← mem_iff_lt_colLen]
          exact hm
        have hT1' : T i' (splitColLeft μ ν c) = a := by
          change (if (i', c) ∈ μ then T i' (splitColLeft μ ν c) else 0) = a at hT1
          rwa [ite_eq_left hm] at hT1
        exact ⟨hij, hT1'⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hij : (i', splitColRight μ ν c) ∈ μ.rowAdd ν := by
          rw [mem_iff_lt_colLen, colLen_rowAdd_splitColRight, ← mem_iff_lt_colLen]
          exact hm
        have hT2' : T i' (splitColRight μ ν c) = a := by
          change (if (i', c) ∈ ν then T i' (splitColRight μ ν c) else 0) = a at hT2
          rwa [ite_eq_left hm] at hT2
        exact ⟨hij, hT2'⟩
  have hcard1 : F₁.card = S₁.card := (Finset.card_image_of_injective F₁ hφ₁_inj).symm
  have hcard2 : F₂.card = S₂.card := (Finset.card_image_of_injective F₂ hφ₂_inj).symm
  change F₁.card + F₂.card = S.card
  rw [hcard1, hcard2, hS_eq, Finset.card_union_of_disjoint hdisj]

/-- **SSYT column-splitting decomposition theorem.** Every semistandard Young tableau `T` of
row-sum shape `μ.rowAdd ν` decomposes into tableaux `T₁` of shape `μ` and `T₂` of shape `ν`
whose contents satisfy `T₁.content + T₂.content = T.content`. -/
theorem exists_ssyt_decomp_rowAdd {μ ν : YoungDiagram}
    (T : SemistandardYoungTableau (μ.rowAdd ν)) :
    ∃ (T₁ : SemistandardYoungTableau μ) (T₂ : SemistandardYoungTableau ν),
      T₁.content + T₂.content = T.content :=
  ⟨pullbackSSYTLeft T, pullbackSSYTRight T, content_pullbackSSYT_add T⟩

/-- **Bounded SSYT column-splitting decomposition theorem.** Every bounded semistandard Young
tableau `T : TauCeti.BoundedSSYT N (μ.rowAdd ν)` decomposes into `T₁ : TauCeti.BoundedSSYT N μ`
and `T₂ : TauCeti.BoundedSSYT N ν` whose weights sum to `T.weight`. -/
theorem exists_boundedSSYT_decomp_rowAdd {N : ℕ} {μ ν : YoungDiagram}
    (T : TauCeti.BoundedSSYT N (μ.rowAdd ν)) :
    ∃ (T₁ : TauCeti.BoundedSSYT N μ) (T₂ : TauCeti.BoundedSSYT N ν),
      TauCeti.BoundedSSYT.weight T₁ + TauCeti.BoundedSSYT.weight T₂ =
        TauCeti.BoundedSSYT.weight T := by
  let T₁ : TauCeti.BoundedSSYT N μ :=
    ⟨pullbackSSYTLeft T.val, fun i c hic ↦ by
      change (if (i, c) ∈ μ then T.val i (splitColLeft μ ν c) else 0) < N
      rw [ite_eq_left hic]
      refine T.property i (splitColLeft μ ν c) ?_
      rw [mem_iff_lt_colLen, colLen_rowAdd_splitColLeft, ← mem_iff_lt_colLen]
      exact hic⟩
  let T₂ : TauCeti.BoundedSSYT N ν :=
    ⟨pullbackSSYTRight T.val, fun i c hic ↦ by
      change (if (i, c) ∈ ν then T.val i (splitColRight μ ν c) else 0) < N
      rw [ite_eq_left hic]
      refine T.property i (splitColRight μ ν c) ?_
      rw [mem_iff_lt_colLen, colLen_rowAdd_splitColRight, ← mem_iff_lt_colLen]
      exact hic⟩
  refine ⟨T₁, T₂, ?_⟩
  ext i
  rw [add_apply, TauCeti.BoundedSSYT.weight_apply, TauCeti.BoundedSSYT.weight_apply,
    TauCeti.BoundedSSYT.weight_apply]
  have h := Finsupp.ext_iff.mp (content_pullbackSSYT_add T.val) (i : ℕ)
  simpa [add_apply] using h

private def castBoundedSSYT {N : ℕ} {μ ν : YoungDiagram} (h : μ = ν)
    (T : TauCeti.BoundedSSYT N μ) : TauCeti.BoundedSSYT N ν :=
  h ▸ T

private theorem weight_castBoundedSSYT {N : ℕ} {μ ν : YoungDiagram} (h : μ = ν)
    (T : TauCeti.BoundedSSYT N μ) :
    TauCeti.BoundedSSYT.weight (castBoundedSSYT h T) = TauCeti.BoundedSSYT.weight T := by
  subst h
  rfl

/-- **Finite-family bounded SSYT column-splitting decomposition theorem.** Every bounded
semistandard Young tableau `T` of shape `rowSumFin f` decomposes into bounded tableaux
`Ts j : TauCeti.BoundedSSYT N (f j)` whose weights sum to `TauCeti.BoundedSSYT.weight T`. -/
theorem exists_boundedSSYT_decomp_rowSumFin {N t : ℕ} (f : Fin t → YoungDiagram)
    (T : TauCeti.BoundedSSYT N (rowSumFin f)) :
    ∃ Ts : ∀ j : Fin t, TauCeti.BoundedSSYT N (f j),
      ∑ j, TauCeti.BoundedSSYT.weight (Ts j) = TauCeti.BoundedSSYT.weight T := by
  induction t with
  | zero =>
    refine ⟨fun j ↦ j.elim0, ?_⟩
    rw [Fin.sum_univ_zero]
    ext i
    rw [FunLike.coe_zero, Pi.zero_apply, TauCeti.BoundedSSYT.weight_apply,
      SemistandardYoungTableau.content_apply]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c hc _
    rw [rowSumFin_zero, mem_cells] at hc
    exact notMem_bot _ hc
  | succ t ih =>
    let T' : TauCeti.BoundedSSYT N ((f 0).rowAdd (rowSumFin fun i ↦ f i.succ)) :=
      castBoundedSSYT (rowSumFin_succ f) T
    obtain ⟨T₀, Trest, hsum⟩ := exists_boundedSSYT_decomp_rowAdd T'
    obtain ⟨Ts', hTs'⟩ := ih (fun i ↦ f i.succ) Trest
    refine ⟨Fin.cases T₀ Ts', ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ]
    rw [hTs', hsum, weight_castBoundedSSYT]

end SSYTDecomp

end YoungDiagram
