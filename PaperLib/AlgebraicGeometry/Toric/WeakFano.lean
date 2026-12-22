module

public import PaperLib.Algebra.AffineMonoid.Seminormal.Basic
public import PaperLib.AlgebraicGeometry.Toric.StarSubdivision
public import PaperLib.AlgebraicGeometry.Toric.SupportFunction.Convexity
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

import PaperLib.Algebra.AffineMonoid.Normal.HochsterGilmer
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Geometry.Toric.Algebraic.Fan.ProjectiveSpace.Basic

/-!
# Weak Fano and Fano Toric Fans, Extended Semigroups, Primitive Collections, and Pyramid Volume

Combinatorial, algebraic, convex-geometric, and measure-theoretic infrastructure for weak Fano and
Fano regular complete toric fans on canonical `TauCeti.Toric.Fan`:

1. **Positive integer relations and toric closed embeddings**: `HasPositiveRelation`,
   `torusCoordHom`, `toricBinomial`, `toricBinomialIdeal`, unconditional kernel identification,
   invertibility and surjectivity under `HasPositiveRelation`, and `toricQuotientAlgEquiv`.
2. **Weak Fano/Fano fans, extended semigroups, normality, and Gorenstein interior**:
   `Fan.IsWeakFano`, `Fan.IsFano`, character criteria, `Fan.extSemigroup`, `Fan.extCone`,
   positivity, lattice saturation, `IsNormalAddMonoid`, Hochster–Gilmer integral closedness of
   `AddMonoidAlgebra k Φ.extSemigroup`, and the Gorenstein shift for topological `interior`.
3. **Primitive collections, Stanley–Reisner ideal, and Newton non-degeneracy**:
   `Fan.IsPrimitiveCollection`, `Fan.stanleyReisnerIdeal`, equality with the non-cone ideal, and
   characteristic-free logarithmic Newton non-degeneracy on regular cones and Fano faces.
4. **Normalized pyramid volume identity**: `(n + 1)! • volume (pyramid K) = n! • volume K` for
   compact convex `K ⊆ Fin n → ℝ`, hence for finite convex hulls with no measurability hypothesis.
5. **Concrete witnesses**: `ℙ¹` (`IsFano`, primitive collections, Stanley–Reisner ideal), a complete
   regular non-weak-Fano fan in `ℝ²` via iterated star subdivisions of `ℙ²`, and positive/negative
   witnesses for `HasPositiveRelation` and `torusCoordHom` surjectivity.
-/

public section

namespace TauCeti.Toric

/-! ### 1. Positive Integer Relations and Toric Closed Embeddings -/

section ToricBinomialEmbedding

section PositiveRelation

variable {ι N : Type*} [Fintype ι] [AddCommGroup N]

/-- A finite family `a : ι → N` admits a *strictly positive integer relation* when there exist
strictly positive natural weights `l : ι → ℕ` satisfying `∑ j, l j • a j = 0`. -/
def HasPositiveRelation (a : ι → N) : Prop :=
  ∃ l : ι → ℕ, (∀ j, 0 < l j) ∧ ∑ j, l j • a j = 0

/-- Definitional unfolding of `HasPositiveRelation`. -/
theorem hasPositiveRelation_def (a : ι → N) :
    HasPositiveRelation a ↔ ∃ l : ι → ℕ, (∀ j, 0 < l j) ∧ ∑ j, l j • a j = 0 := Iff.rfl

@[grind =] theorem hasPositiveRelation_iff (a : ι → N) :
    HasPositiveRelation a ↔ ∃ l : ι → ℕ, (∀ j, 0 < l j) ∧ ∑ j, l j • a j = 0 := Iff.rfl

/-- Equivalent characterization of `HasPositiveRelation` via strictly positive integer weights. -/
theorem hasPositiveRelation_iff_zsmul (a : ι → N) :
    HasPositiveRelation a ↔ ∃ l : ι → ℤ, (∀ j, 0 < l j) ∧ ∑ j, l j • a j = 0 := by
  refine ⟨fun ⟨l, hl, hs⟩ ↦ ⟨fun j ↦ (l j : ℤ), fun j ↦ Int.natCast_pos.2 (hl j),
    by simpa only [natCast_zsmul] using hs⟩, fun ⟨l, hl, hs⟩ ↦ ⟨fun j ↦ (l j).toNat,
      fun j ↦ Int.lt_toNat.2 (hl j), ?_⟩⟩
  simpa only [← natCast_zsmul, fun j ↦ Int.toNat_of_nonneg (hl j).le] using hs

/-- Under `HasPositiveRelation a`, group generation `AddSubgroup.closure (Set.range a) = ⊤`
upgrades to submonoid generation `AddSubmonoid.closure (Set.range a) = ⊤`. -/
theorem addSubmonoidClosure_eq_top_of_hasPositiveRelation {a : ι → N}
    (hpos : HasPositiveRelation a) (hspan : AddSubgroup.closure (Set.range a) = ⊤) :
    AddSubmonoid.closure (Set.range a) = ⊤ := by
  classical
  obtain ⟨l, hlpos, hsum⟩ := hpos
  have hneg : ∀ j : ι, -a j ∈ AddSubmonoid.closure (Set.range a) := fun j ↦ by
    have hsplit : ∑ k : ι, l k • a k = l j • a j + ∑ k ∈ Finset.univ.erase j, l k • a k :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
    rw [show l j = (l j - 1) + 1 from (Nat.sub_add_cancel (hlpos j)).symm, add_nsmul, one_nsmul,
      hsum] at hsplit
    have heq : ((l j - 1) • a j + ∑ k ∈ Finset.univ.erase j, l k • a k) + a j = 0 := by
      rw [hsplit]; abel
    rw [← eq_neg_of_add_eq_zero_left heq]
    exact add_mem (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self j)) _)
      (sum_mem fun k _ ↦ nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self k)) _)
  let G : AddSubgroup N :=
    { toAddSubmonoid := AddSubmonoid.closure (Set.range a)
      neg_mem' := fun {x} hx ↦ AddSubmonoid.closure_induction
        (motive := fun x _ ↦ -x ∈ AddSubmonoid.closure (Set.range a))
        (by rintro _ ⟨j, rfl⟩; exact hneg j) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [neg_add]; exact add_mem ha hb) hx }
  have hle : AddSubgroup.closure (Set.range a) ≤ G :=
    (AddSubgroup.closure_le G).2 fun _ hx ↦ AddSubmonoid.subset_closure hx
  rw [hspan] at hle; exact top_unique fun _ _ ↦ hle trivial

end PositiveRelation

section TorusHom

variable (R : Type*) [CommSemiring R] {ι N : Type*} [AddCommGroup N]

/-- The torus coordinate algebra homomorphism `MvPolynomial ι R →ₐ[R] AddMonoidAlgebra R N`
sending each coordinate variable `X j` to `single (a j) 1`. -/
noncomputable def torusCoordHom (a : ι → N) : MvPolynomial ι R →ₐ[R] AddMonoidAlgebra R N :=
  MvPolynomial.aeval (fun j ↦ AddMonoidAlgebra.single (a j) (1 : R))

/-- Definitional unfolding of `torusCoordHom`. -/
theorem torusCoordHom_def (a : ι → N) :
    torusCoordHom R a = MvPolynomial.aeval (fun j ↦ AddMonoidAlgebra.single (a j) (1 : R)) := (rfl)

@[simp, grind =] theorem torusCoordHom_X (a : ι → N) (j : ι) :
    torusCoordHom R a (MvPolynomial.X j) = AddMonoidAlgebra.single (a j) (1 : R) := by
  simp [torusCoordHom_def]

@[simp, grind =] theorem torusCoordHom_monomial (a : ι → N) (d : ι →₀ ℕ) (r : R) :
    torusCoordHom R a (MvPolynomial.monomial d r) =
      AddMonoidAlgebra.single (d.sum fun j k ↦ k • a j) r := by
  classical
  rw [MvPolynomial.monomial_eq, map_mul, torusCoordHom_def, MvPolynomial.aeval_C,
    ← torusCoordHom_def, Algebra.algebraMap_eq_smul_one, Finsupp.prod, map_prod]
  simp_rw [map_pow]
  have hprod : ∏ j ∈ d.support, (torusCoordHom R a (MvPolynomial.X j)) ^ (d j) =
      AddMonoidAlgebra.single (d.sum fun j k ↦ k • a j) (1 : R) := by
    rw [Finsupp.sum]
    refine Finset.induction_on d.support (by simp [AddMonoidAlgebra.one_def]) fun j s hjs ih ↦ ?_
    rw [Finset.prod_insert hjs, Finset.sum_insert hjs, ih, torusCoordHom_X,
      AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_mul_single, one_mul]
  rw [hprod, smul_mul_assoc, one_mul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

end TorusHom

section BinomialIdeal

variable (R : Type*) [CommRing R] {ι N : Type*} [Fintype ι] [AddCommGroup N]

/-- The toric binomial `∏ j, X j ^ (-l j).toNat - ∏ j, X j ^ (l j).toNat` for `l : ι → ℤ`. -/
noncomputable def toricBinomial (l : ι → ℤ) : MvPolynomial ι R :=
  (∏ j : ι, (MvPolynomial.X j : MvPolynomial ι R) ^ (-l j).toNat) -
    (∏ j : ι, (MvPolynomial.X j : MvPolynomial ι R) ^ (l j).toNat)

/-- Definitional unfolding of `toricBinomial`. -/
theorem toricBinomial_def (l : ι → ℤ) :
    toricBinomial R l =
      (∏ j : ι, (MvPolynomial.X j : MvPolynomial ι R) ^ (-l j).toNat) -
        (∏ j : ι, (MvPolynomial.X j : MvPolynomial ι R) ^ (l j).toNat) := (rfl)

/-- The toric binomial ideal generated by `toricBinomial R l` over all `∑ j, l j • a j = 0`. -/
noncomputable def toricBinomialIdeal (a : ι → N) : Ideal (MvPolynomial ι R) :=
  Ideal.span (toricBinomial R '' {l : ι → ℤ | ∑ j, l j • a j = 0})

/-- Definitional unfolding of `toricBinomialIdeal`. -/
theorem toricBinomialIdeal_def (a : ι → N) :
    toricBinomialIdeal R a =
      Ideal.span (toricBinomial R '' {l : ι → ℤ | ∑ j, l j • a j = 0}) := (rfl)

/-- Every relation binomial `toricBinomial R l` with `∑ j, l j • a j = 0` lies in
`toricBinomialIdeal R a`. -/
theorem toricBinomial_mem_toricBinomialIdeal {a : ι → N} {l : ι → ℤ}
    (hl : ∑ j, l j • a j = 0) : toricBinomial R l ∈ toricBinomialIdeal R a :=
  Ideal.subset_span ⟨l, hl, rfl⟩

private lemma prod_X_pow_eq_monomial (u : ι → ℕ) :
    (∏ j : ι, (MvPolynomial.X j : MvPolynomial ι R) ^ u j) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm u) (1 : R) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset _
    (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  rfl

private lemma finsupp_sum_nsmul_eq_zsmul (a : ι → N) (u : ι →₀ ℕ) :
    (u.sum fun j k ↦ k • a j) = ∑ j : ι, (u j : ℤ) • a j := by
  rw [Finsupp.sum_fintype u (fun j k ↦ k • a j) (fun _ ↦ zero_nsmul _)]
  exact Finset.sum_congr rfl fun _ _ ↦ (natCast_zsmul _ _).symm

/-- Any difference `monomial u 1 - monomial v 1` with equal `a`-weights lies in
`toricBinomialIdeal R a`. -/
theorem monomial_sub_monomial_mem_toricBinomialIdeal {a : ι → N} {u v : ι →₀ ℕ}
    (huv : (u.sum fun j k ↦ k • a j) = (v.sum fun j k ↦ k • a j)) :
    MvPolynomial.monomial u (1 : R) - MvPolynomial.monomial v (1 : R) ∈
      toricBinomialIdeal R a := by
  let l : ι → ℤ := fun j ↦ (v j : ℤ) - (u j : ℤ)
  have hl : ∑ j : ι, l j • a j = 0 := by
    simp only [l, sub_smul, Finset.sum_sub_distrib, ← finsupp_sum_nsmul_eq_zsmul, huv, sub_self]
  let w : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ min (u j) (v j)
  have hu : w + Finsupp.equivFunOnFinite.symm (fun j ↦ (-l j).toNat) = u := by
    ext j; change min (u j) (v j) + (-((v j : ℤ) - (u j : ℤ))).toNat = u j; omega
  have hv : w + Finsupp.equivFunOnFinite.symm (fun j ↦ (l j).toNat) = v := by
    ext j; change min (u j) (v j) + ((v j : ℤ) - (u j : ℤ)).toNat = v j; omega
  rw [show MvPolynomial.monomial u (1 : R) - MvPolynomial.monomial v (1 : R) =
      MvPolynomial.monomial w (1 : R) * toricBinomial R l by
    rw [toricBinomial_def, prod_X_pow_eq_monomial, prod_X_pow_eq_monomial, mul_sub,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, hu, hv]]
  exact Ideal.mul_mem_left _ _ (toricBinomial_mem_toricBinomialIdeal R hl)

/-- The kernel of `torusCoordHom R a` coincides unconditionally with `toricBinomialIdeal R a`. -/
theorem ker_torusCoordHom_eq_toricBinomialIdeal (a : ι → N) :
    RingHom.ker (torusCoordHom R a).toRingHom = toricBinomialIdeal R a := by
  classical
  refine le_antisymm ?_ ?_
  · intro f hf
    change torusCoordHom R a f = 0 at hf
    let φ : (ι →₀ ℕ) → N := fun d ↦ d.sum fun j k ↦ k • a j
    have hf_sum : f = ∑ g ∈ f.support.image φ, ∑ d ∈ f.support.filter (fun d ↦ φ d = g),
        MvPolynomial.C (f.coeff d) * MvPolynomial.monomial d (1 : R) := by
      conv_rhs => rw [Finset.sum_fiberwise_of_maps_to (fun _ hd ↦ Finset.mem_image_of_mem φ hd)]
      conv_lhs => rw [f.as_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hf_sum]; refine Submodule.sum_mem _ fun g hg ↦ ?_
    obtain ⟨d₀, _, rfl⟩ := Finset.mem_image.1 hg
    have hcoeff : ∑ d ∈ f.support.filter (fun d ↦ φ d = φ d₀), f.coeff d = 0 := by
      let ev : AddMonoidAlgebra R N →+ R :=
        (FunLike.evalAddMonoidHom (N →₀ R) (φ d₀)).comp
          AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
      have h0 : ev (torusCoordHom R a f) = 0 := by rw [hf, map_zero]
      rw [f.as_sum, map_sum, map_sum] at h0
      have hs : ∀ d : ι →₀ ℕ, ev (torusCoordHom R a (MvPolynomial.monomial d (f.coeff d))) =
          if φ d = φ d₀ then f.coeff d else 0 := fun d ↦ by
        rw [torusCoordHom_monomial]
        change (AddMonoidAlgebra.single (φ d) (f.coeff d)).coeff (φ d₀) = _
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        exact if_congr eq_comm rfl rfl
      simpa only [hs, ← Finset.sum_filter] using h0
    have hzero : ∑ d ∈ f.support.filter (fun d ↦ φ d = φ d₀),
        MvPolynomial.C (f.coeff d) * MvPolynomial.monomial d₀ (1 : R) = 0 := by
      rw [← Finset.sum_mul, ← map_sum, hcoeff, map_zero, zero_mul]
    rw [show ∑ d ∈ f.support.filter (fun d ↦ φ d = φ d₀),
        MvPolynomial.C (f.coeff d) * MvPolynomial.monomial d (1 : R) =
        ∑ d ∈ f.support.filter (fun d ↦ φ d = φ d₀), MvPolynomial.C (f.coeff d) *
          (MvPolynomial.monomial d (1 : R) - MvPolynomial.monomial d₀ (1 : R)) by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hzero, sub_zero]]
    exact Submodule.sum_mem _ fun _ hd ↦ Ideal.mul_mem_left _ _
      (monomial_sub_monomial_mem_toricBinomialIdeal R (Finset.mem_filter.1 hd).2)
  · rw [toricBinomialIdeal_def, Ideal.span_le]; rintro _ ⟨l, hl, rfl⟩
    change torusCoordHom R a (toricBinomial R l) = 0
    rw [toricBinomial_def, prod_X_pow_eq_monomial, prod_X_pow_eq_monomial, map_sub,
      torusCoordHom_monomial, torusCoordHom_monomial, sub_eq_zero]
    congr 1; rw [finsupp_sum_nsmul_eq_zsmul, finsupp_sum_nsmul_eq_zsmul]
    refine eq_of_sub_eq_zero ?_; rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j : ι,
        ((Finsupp.equivFunOnFinite.symm (fun k ↦ (-l k).toNat) j : ℤ) • a j) -
          ((Finsupp.equivFunOnFinite.symm (fun k ↦ (l k).toNat) j : ℤ) • a j) = -(l j • a j) := by
      intro j; change ((-l j).toNat : ℤ) • a j - ((l j).toNat : ℤ) • a j = -(l j • a j)
      rw [← sub_smul, ← neg_smul]; congr 1; omega
    simp_rw [hterm, Finset.sum_neg_distrib]; rw [hl, neg_zero]

/-- Under `HasPositiveRelation a`, every variable `X j` becomes a unit in
`MvPolynomial ι R ⧸ toricBinomialIdeal R a`. -/
theorem isUnit_mk_X_of_hasPositiveRelation {a : ι → N} (hpos : HasPositiveRelation a) (j : ι) :
    IsUnit (Ideal.Quotient.mk (toricBinomialIdeal R a) (MvPolynomial.X j)) := by
  classical
  obtain ⟨l, hlpos, hsum⟩ := hpos
  have hmem : (1 : MvPolynomial ι R) - ∏ k : ι, MvPolynomial.X k ^ l k ∈
      toricBinomialIdeal R a := by
    simpa [toricBinomial_def] using
      toricBinomial_mem_toricBinomialIdeal R (l := fun k ↦ (l k : ℤ))
        (by simpa only [natCast_zsmul] using hsum)
  have hprod : ∏ k : ι,
      Ideal.Quotient.mk (toricBinomialIdeal R a) (MvPolynomial.X k) ^ l k = 1 := by
    simp_rw [← map_pow]; rw [← map_prod]; exact (Ideal.Quotient.eq.2 hmem).symm
  exact isUnit_of_dvd_one (hprod ▸ dvd_trans (dvd_pow_self _ (hlpos j).ne')
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)))

/-- Under `HasPositiveRelation a` and `AddSubgroup.closure (Set.range a) = ⊤`, `torusCoordHom R a`
is surjective. -/
theorem torusCoordHom_surjective_of_hasPositiveRelation {a : ι → N}
    (hpos : HasPositiveRelation a) (hspan : AddSubgroup.closure (Set.range a) = ⊤) :
    Function.Surjective (torusCoordHom R a) := by
  have hmon := addSubmonoidClosure_eq_top_of_hasPositiveRelation hpos hspan
  have hof : ∀ g : N, AddMonoidAlgebra.single g (1 : R) ∈ (torusCoordHom R a).range := fun g ↦ by
    have hg : g ∈ AddSubmonoid.closure (Set.range a) := by rw [hmon]; trivial
    exact AddSubmonoid.closure_induction
      (motive := fun g _ ↦ AddMonoidAlgebra.single g (1 : R) ∈ (torusCoordHom R a).range)
      (by rintro _ ⟨j, rfl⟩; exact ⟨MvPolynomial.X j, torusCoordHom_X R a j⟩)
      ⟨1, by rw [map_one]; rfl⟩
      (fun _ _ _ _ ⟨fx, hfx⟩ ⟨fy, hfy⟩ ↦
        ⟨fx * fy, by rw [map_mul, hfx, hfy, AddMonoidAlgebra.single_mul_single, one_mul]⟩) hg
  exact fun x ↦ AddMonoidAlgebra.induction_on x hof
    (fun _ _ hx hy ↦ add_mem hx hy) (fun r _ hx ↦ Subalgebra.smul_mem _ hx r)

/-- Canonical `R`-algebra isomorphism
`(MvPolynomial ι R ⧸ toricBinomialIdeal R a) ≃ₐ[R] AddMonoidAlgebra R N` when `a : ι → N` admits a
strictly positive integer relation and generates `N`. -/
noncomputable def toricQuotientAlgEquiv (a : ι → N) (hpos : HasPositiveRelation a)
    (hspan : AddSubgroup.closure (Set.range a) = ⊤) :
    (MvPolynomial ι R ⧸ toricBinomialIdeal R a) ≃ₐ[R] AddMonoidAlgebra R N :=
  AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ (toricBinomialIdeal R a) (torusCoordHom R a) fun p hp ↦ by
      rw [← ker_torusCoordHom_eq_toricBinomialIdeal R a] at hp
      exact hp)
    ⟨fun x y hxy ↦ Quotient.inductionOn₂ x y (fun p q hpq ↦ by
      refine Ideal.Quotient.eq.2 ?_
      rw [← ker_torusCoordHom_eq_toricBinomialIdeal R a, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, map_sub, sub_eq_zero]
      exact hpq) hxy,
    fun y ↦ let ⟨p, hp⟩ := torusCoordHom_surjective_of_hasPositiveRelation R hpos hspan y
      ⟨Ideal.Quotient.mk _ p, hp⟩⟩

@[simp, grind =] theorem toricQuotientAlgEquiv_mk (a : ι → N) (hpos : HasPositiveRelation a)
    (hspan : AddSubgroup.closure (Set.range a) = ⊤) (f : MvPolynomial ι R) :
    toricQuotientAlgEquiv R a hpos hspan (Ideal.Quotient.mk (toricBinomialIdeal R a) f) =
      torusCoordHom R a f := (rfl)

@[grind =] theorem toricQuotientAlgEquiv_mk_X (a : ι → N) (hpos : HasPositiveRelation a)
    (hspan : AddSubgroup.closure (Set.range a) = ⊤) (j : ι) :
    toricQuotientAlgEquiv R a hpos hspan
        (Ideal.Quotient.mk (toricBinomialIdeal R a) (MvPolynomial.X j)) =
      AddMonoidAlgebra.single (a j) (1 : R) := by
  rw [toricQuotientAlgEquiv_mk, torusCoordHom_X]

@[simp] theorem toricQuotientAlgEquiv_symm_single (a : ι → N) (hpos : HasPositiveRelation a)
    (hspan : AddSubgroup.closure (Set.range a) = ⊤) (j : ι) :
    (toricQuotientAlgEquiv R a hpos hspan).symm (AddMonoidAlgebra.single (a j) (1 : R)) =
      Ideal.Quotient.mk (toricBinomialIdeal R a) (MvPolynomial.X j) :=
  (toricQuotientAlgEquiv R a hpos hspan).injective (by simp)

end BinomialIdeal

end ToricBinomialEmbedding

/-! ### 2. Weak Fano and Fano Fans, Extended Semigroups, Normality, and Topological Interior -/

namespace Fan

section WeakFanoAndFano

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- A finite toric fan `Φ` is *weak Fano* if it is complete, regular, and its anticanonical
support function `-Φ.canonicalSupportFunction hreg` is upper convex (`-K_{X_Φ}` is nef). -/
def IsWeakFano (Φ : Fan i) : Prop :=
  ∃ hreg : Φ.IsRegular, Φ.IsComplete ∧ (-Φ.canonicalSupportFunction hreg).IsUpperConvex

/-- Definitional unfolding of `Fan.IsWeakFano`. -/
theorem isWeakFano_def (Φ : Fan i) :
    Φ.IsWeakFano ↔
      ∃ hreg : Φ.IsRegular, Φ.IsComplete ∧ (-Φ.canonicalSupportFunction hreg).IsUpperConvex :=
  Iff.rfl

/-- A finite toric fan `Φ` is *Fano* if it is complete, regular, and its anticanonical support
function `-Φ.canonicalSupportFunction hreg` is strictly upper convex on maximal cones. -/
def IsFano (Φ : Fan i) : Prop :=
  ∃ hreg : Φ.IsRegular, Φ.IsComplete ∧
    (-Φ.canonicalSupportFunction hreg).IsStrictlyUpperConvexOnMaximal

/-- Definitional unfolding of `Fan.IsFano`. -/
theorem isFano_def (Φ : Fan i) :
    Φ.IsFano ↔
      ∃ hreg : Φ.IsRegular, Φ.IsComplete ∧
        (-Φ.canonicalSupportFunction hreg).IsStrictlyUpperConvexOnMaximal := Iff.rfl

/-- Every weak Fano fan is regular. -/
theorem IsWeakFano.isRegular {Φ : Fan i} (hΦ : Φ.IsWeakFano) : Φ.IsRegular := hΦ.1

/-- Every weak Fano fan is complete. -/
theorem IsWeakFano.isComplete {Φ : Fan i} (hΦ : Φ.IsWeakFano) : Φ.IsComplete := hΦ.2.1

/-- The anticanonical support function of a weak Fano fan is upper convex. -/
theorem IsWeakFano.isUpperConvex_neg_canonicalSupportFunction {Φ : Fan i} (hΦ : Φ.IsWeakFano) :
    (-Φ.canonicalSupportFunction hΦ.isRegular).IsUpperConvex := hΦ.2.2

/-- Every Fano fan is weak Fano. -/
theorem IsFano.isWeakFano {Φ : Fan i} (hΦ : Φ.IsFano) : Φ.IsWeakFano :=
  ⟨hΦ.1, hΦ.2.1, (SupportFunction.isStrictlyUpperConvexOnMaximal_iff.1 hΦ.2.2).1⟩

/-- Every Fano fan is regular. -/
theorem IsFano.isRegular {Φ : Fan i} (hΦ : Φ.IsFano) : Φ.IsRegular := hΦ.1

/-- Every Fano fan is complete. -/
theorem IsFano.isComplete {Φ : Fan i} (hΦ : Φ.IsFano) : Φ.IsComplete := hΦ.2.1

/-- The anticanonical support function of a Fano fan is strictly upper convex on maximal cones. -/
theorem IsFano.isStrictlyUpperConvexOnMaximal_neg_canonicalSupportFunction {Φ : Fan i}
    (hΦ : Φ.IsFano) :
    (-Φ.canonicalSupportFunction hΦ.isRegular).IsStrictlyUpperConvexOnMaximal := hΦ.2.2

private lemma neg_canonicalSupportFunction_on_cone_sum {Φ : Fan i} (hreg : Φ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) {x : V} (hx : x ∈ σ) :
    ∃ c : Φ.Ray →₀ ℝ, (∀ ρ ∈ c.support, ρ.toCone ≤ ⟨σ, hσ⟩) ∧ (∀ ρ, 0 ≤ c ρ) ∧
      (∑ ρ ∈ c.support, c ρ • i (Φ.rayGenerator ρ) = x) ∧
      (-Φ.canonicalSupportFunction hreg) ⟨x, Φ.subset_support hσ hx⟩ =
        ∑ ρ ∈ c.support, c ρ * (-1 : ℝ) := by
  obtain ⟨m', hm'⟩ := (-Φ.canonicalSupportFunction hreg).exists_character σ hσ
  have hm'_coe : ∀ (y : V) (hy : y ∈ σ),
      (-Φ.canonicalSupportFunction hreg) ⟨y, Φ.subset_support hσ hy⟩ =
        Φ.lattice.realCharacter m' y := fun y hy ↦ by
    simpa only [SupportFunction.toFun_eq_coe] using hm' y hy
  have hx' : x ∈ PointedCone.hull ℝ
      ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨σ, hσ⟩}) := by
    rwa [Φ.hull_rayGenerator_eq_cone ⟨σ, hσ⟩]
  obtain ⟨c, hc_supp, hc0, hcx⟩ := PointedCone.mem_hull_image_iff_linearCombination.1 hx'
  rw [Finsupp.mem_supported'] at hc_supp
  have hsupp : ∀ ρ ∈ c.support, ρ.toCone ≤ ⟨σ, hσ⟩ := fun ρ hρ ↦ by
    by_contra hnot; exact Finsupp.mem_support_iff.1 hρ (hc_supp ρ hnot)
  have hsum : ∑ ρ ∈ c.support, c ρ • i (Φ.rayGenerator ρ) = x := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hcx
  refine ⟨c, hsupp, hc0, hsum, ?_⟩
  rw [hm'_coe x hx, ← hsum, map_sum]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  have hval := hm'_coe (i (Φ.rayGenerator ρ)) (Φ.rayGenerator_mem_of_le (hsupp ρ hρ))
  rw [SupportFunction.neg_apply, Φ.canonicalSupportFunction_apply_rayGenerator hreg ρ] at hval
  rw [map_smul, smul_eq_mul, ← hval]

private lemma neg_canonicalSupportFunction_eq_realCharacter_on_cone_iff {Φ : Fan i}
    (hreg : Φ.IsRegular) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) (m : N →+ ℤ) :
    (∀ (x : V) (hx : x ∈ σ),
      (-Φ.canonicalSupportFunction hreg) ⟨x, Φ.subset_support hσ hx⟩ =
        Φ.lattice.realCharacter m x) ↔
      ∀ ρ : Φ.Ray, ρ.toCone ≤ ⟨σ, hσ⟩ → m (Φ.rayGenerator ρ) = -1 := by
  constructor
  · intro h ρ hρ
    have hval := h (i (Φ.rayGenerator ρ)) (Φ.rayGenerator_mem_of_le hρ)
    rw [SupportFunction.neg_apply, Φ.canonicalSupportFunction_apply_rayGenerator hreg ρ,
      Φ.lattice.realCharacter_apply] at hval
    exact_mod_cast hval.symm
  · intro h x hx
    obtain ⟨c, hsupp, _, hsum, hψ⟩ := neg_canonicalSupportFunction_on_cone_sum hreg hσ hx
    rw [hψ, ← hsum, map_sum]
    exact Finset.sum_congr rfl fun ρ hρ ↦ by
      rw [map_smul, smul_eq_mul, Φ.lattice.realCharacter_apply, h ρ (hsupp ρ hρ),
        Int.cast_neg, Int.cast_one]

private lemma mem_sectionPolytope_neg_canonical_of_le {Φ : Fan i} (hreg : Φ.IsRegular)
    {m : N →+ ℤ} (hm : ∀ ρ : Φ.Ray, -1 ≤ m (Φ.rayGenerator ρ)) :
    Φ.lattice.realCharacter m ∈
      Φ.sectionPolytope (Φ.divisorOfSupportFunction (-Φ.canonicalSupportFunction hreg)) := by
  rw [mem_sectionPolytope_iff]; intro ρ
  rw [map_neg, Φ.divisorOfSupportFunction_canonicalSupportFunction hreg, FunLike.coe_neg,
    Pi.neg_apply, canonicalDivisor_apply, neg_neg, Φ.lattice.realCharacter_apply]
  exact_mod_cast hm ρ

/-- Character characterization of weak Fano fans. -/
theorem isWeakFano_iff_exists_character (Φ : Fan i) :
    Φ.IsWeakFano ↔
      Φ.IsComplete ∧ Φ.IsRegular ∧
        ∀ (σ : PointedCone ℝ V) (hσ : σ ∈ Φ.cones), ∃ m : N →+ ℤ,
          (∀ ρ : Φ.Ray, ρ.toCone ≤ ⟨σ, hσ⟩ → m (Φ.rayGenerator ρ) = -1) ∧
          (∀ ρ : Φ.Ray, -1 ≤ m (Φ.rayGenerator ρ)) := by
  constructor
  · rintro ⟨hreg, hcomp, huc⟩
    refine ⟨hcomp, hreg, fun σ hσ ↦ ?_⟩
    obtain ⟨m, hmeq, hmle⟩ := SupportFunction.isUpperConvex_iff.1 huc σ hσ
    refine ⟨m, (neg_canonicalSupportFunction_eq_realCharacter_on_cone_iff hreg hσ m).1 hmeq,
      fun ρ ↦ ?_⟩
    have hρ := hmle ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩
    rw [SupportFunction.neg_apply, Φ.canonicalSupportFunction_apply_rayGenerator hreg ρ,
      Φ.lattice.realCharacter_apply] at hρ
    exact_mod_cast hρ
  · rintro ⟨hcomp, hreg, hchar⟩
    refine ⟨hreg, hcomp,
      (SupportFunction.isUpperConvex_iff_forall_cone_exists_mem_sectionPolytope _).2 fun σ hσ ↦ ?_⟩
    obtain ⟨m, hmeq, hmge⟩ := hchar σ hσ
    exact ⟨m, (neg_canonicalSupportFunction_eq_realCharacter_on_cone_iff hreg hσ m).2 hmeq,
      mem_sectionPolytope_neg_canonical_of_le hreg hmge⟩

/-- Character characterization of Fano fans. -/
theorem isFano_iff_exists_character (Φ : Fan i) :
    Φ.IsFano ↔
      Φ.IsComplete ∧ Φ.IsRegular ∧
        ∀ (σ : PointedCone ℝ V) (hσ : Maximal (· ∈ Φ.cones) σ), ∃ m : N →+ ℤ,
          (∀ ρ : Φ.Ray, ρ.toCone ≤ ⟨σ, hσ.prop⟩ → m (Φ.rayGenerator ρ) = -1) ∧
          (∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ ⟨σ, hσ.prop⟩ → -1 < m (Φ.rayGenerator ρ)) := by
  classical
  constructor
  · rintro ⟨hreg, hcomp, hstrict⟩
    refine ⟨hcomp, hreg, fun σ hσ ↦ ?_⟩
    obtain ⟨m, hmeq, hmlt⟩ :=
      (SupportFunction.isStrictlyUpperConvexOnMaximal_iff.1 hstrict).2 σ hσ
    refine ⟨m, (neg_canonicalSupportFunction_eq_realCharacter_on_cone_iff hreg hσ.prop m).1 hmeq,
      fun ρ hρ ↦ ?_⟩
    have hnot : i (Φ.rayGenerator ρ) ∉ σ := fun hmem ↦ hρ <| by
      change ρ.toCone.val ≤ σ
      rw [Φ.toCone_eq_hull_rayGenerator ρ, PointedCone.hull, Submodule.span_le]
      rintro _ rfl; exact hmem
    have hlt := hmlt ⟨i (Φ.rayGenerator ρ), Φ.rayGenerator_mem_support ρ⟩ hnot
    rw [SupportFunction.neg_apply, Φ.canonicalSupportFunction_apply_rayGenerator hreg ρ,
      Φ.lattice.realCharacter_apply] at hlt
    exact_mod_cast hlt
  · rintro ⟨hcomp, hreg, hchar⟩
    have huc : (-Φ.canonicalSupportFunction hreg).IsUpperConvex := by
      rw [SupportFunction.isUpperConvex_iff_forall_maximal]
      intro σ hσ; obtain ⟨m, hmeq, hmlt⟩ := hchar σ hσ
      have hmemP := mem_sectionPolytope_neg_canonical_of_le hreg fun ρ ↦
        if hρ : ρ.toCone ≤ ⟨σ, hσ.prop⟩ then (hmeq ρ hρ).ge else (hmlt ρ hρ).le
      rw [sectionPolytope_divisorOfSupportFunction_eq] at hmemP
      exact ⟨m, (neg_canonicalSupportFunction_eq_realCharacter_on_cone_iff hreg hσ.prop m).2 hmeq,
        hmemP⟩
    refine ⟨hreg, hcomp, SupportFunction.isStrictlyUpperConvexOnMaximal_iff.2 ⟨huc, fun σ hσ ↦ ?_⟩⟩
    obtain ⟨m, hmeq, hmlt⟩ := hchar σ hσ
    refine ⟨m, (neg_canonicalSupportFunction_eq_realCharacter_on_cone_iff hreg hσ.prop m).2 hmeq,
      fun y hy ↦ ?_⟩
    obtain ⟨τ, hτ, hyτ⟩ := Φ.mem_support.1 y.property
    obtain ⟨c, _, hc0, hsum, hψy⟩ := neg_canonicalSupportFunction_on_cone_sum hreg hτ hyτ
    have hex : ∃ ρ₀ ∈ c.support, ¬ ρ₀.toCone ≤ ⟨σ, hσ.prop⟩ := by
      by_contra hall; push Not at hall; apply hy; rw [← hsum]
      exact Submodule.sum_mem σ fun ρ hρ ↦
        σ.smul_mem (hc0 ρ) (Φ.rayGenerator_mem_of_le (hall ρ hρ))
    obtain ⟨ρ₀, hρ₀, hρ₀_not⟩ := hex
    rw [hψy, ← hsum, map_sum]
    simp_rw [map_smul, smul_eq_mul, Φ.lattice.realCharacter_apply]
    exact Finset.sum_lt_sum (fun ρ _ ↦ mul_le_mul_of_nonneg_left (by
        by_cases hρσ : ρ.toCone ≤ ⟨σ, hσ.prop⟩
        · exact_mod_cast (hmeq ρ hρσ).ge
        · exact_mod_cast (hmlt ρ hρσ).le) (hc0 ρ))
      ⟨ρ₀, hρ₀, mul_lt_mul_of_pos_left (by exact_mod_cast hmlt ρ₀ hρ₀_not)
        (lt_of_le_of_ne (hc0 ρ₀) (Ne.symm (Finsupp.mem_support_iff.1 hρ₀)))⟩

end WeakFanoAndFano

section ExtendedSemigroupAndInterior

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The extended semigroup `S_Φ ⊆ ℤ × N` generated by `(1, 0)` and `(1, Φ.rayGenerator ρ)`. -/
noncomputable def extSemigroup (Φ : Fan i) : AddSubmonoid (ℤ × N) :=
  AddSubmonoid.closure
    (insert ((1 : ℤ), (0 : N)) (Set.range fun ρ : Φ.Ray ↦ ((1 : ℤ), Φ.rayGenerator ρ)))

/-- Definitional unfolding of `Φ.extSemigroup`. -/
theorem extSemigroup_def (Φ : Fan i) :
    Φ.extSemigroup = AddSubmonoid.closure
      (insert ((1 : ℤ), (0 : N)) (Set.range fun ρ : Φ.Ray ↦ ((1 : ℤ), Φ.rayGenerator ρ))) := (rfl)

@[simp] theorem one_zero_mem_extSemigroup (Φ : Fan i) : ((1 : ℤ), (0 : N)) ∈ Φ.extSemigroup :=
  AddSubmonoid.subset_closure (Set.mem_insert _ _)

@[simp] theorem one_rayGenerator_mem_extSemigroup (Φ : Fan i) (ρ : Φ.Ray) :
    ((1 : ℤ), Φ.rayGenerator ρ) ∈ Φ.extSemigroup :=
  AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ ⟨ρ, rfl⟩)

/-- Every element of `Φ.extSemigroup` has nonnegative first coordinate and vanishes when it is `0`.
-/
theorem fst_nonneg_and_eq_zero_of_mem_extSemigroup {Φ : Fan i} {x : ℤ × N}
    (hx : x ∈ Φ.extSemigroup) : 0 ≤ x.1 ∧ (x.1 = 0 → x = 0) :=
  AddSubmonoid.closure_induction
    (fun _ h ↦ by rcases h with rfl | ⟨_, rfl⟩ <;> exact ⟨by norm_num, fun h ↦ by norm_num at h⟩)
    ⟨le_rfl, fun _ ↦ rfl⟩ (fun a b _ _ ⟨ha0, ha⟩ ⟨hb0, hb⟩ ↦
      ⟨add_nonneg ha0 hb0, fun hab ↦ by
        have : a.1 + b.1 = 0 := hab
        rw [ha (by omega), hb (by omega), add_zero]⟩) hx

/-- Positivity of `Φ.extSemigroup`: `0` is the only invertible element of `Φ.extSemigroup`. -/
theorem extSemigroup_eq_zero_of_add_eq_zero {Φ : Fan i} {x y : ℤ × N}
    (hx : x ∈ Φ.extSemigroup) (hy : y ∈ Φ.extSemigroup) (hxy : x + y = 0) : x = 0 := by
  have hx0 := fst_nonneg_and_eq_zero_of_mem_extSemigroup hx
  have hy0 := fst_nonneg_and_eq_zero_of_mem_extSemigroup hy
  have : x.1 + y.1 = 0 := congrArg Prod.fst hxy
  exact hx0.2 (by omega)

/-- The extended pointed cone `C_Φ ⊆ ℝ × V` generated by `(1, 0)` and `(1, i (Φ.rayGenerator ρ))`.
-/
noncomputable def extCone (Φ : Fan i) : PointedCone ℝ (ℝ × V) :=
  PointedCone.hull ℝ
    (insert ((1 : ℝ), (0 : V)) (Set.range fun ρ : Φ.Ray ↦ ((1 : ℝ), i (Φ.rayGenerator ρ))))

/-- Definitional unfolding of `Φ.extCone`. -/
theorem extCone_def (Φ : Fan i) :
    Φ.extCone = PointedCone.hull ℝ
      (insert ((1 : ℝ), (0 : V)) (Set.range fun ρ : Φ.Ray ↦ ((1 : ℝ), i (Φ.rayGenerator ρ)))) :=
  (rfl)

@[simp] theorem one_zero_mem_extCone (Φ : Fan i) : ((1 : ℝ), (0 : V)) ∈ Φ.extCone :=
  PointedCone.subset_hull (Set.mem_insert _ _)

@[simp] theorem one_rayGenerator_mem_extCone (Φ : Fan i) (ρ : Φ.Ray) :
    ((1 : ℝ), i (Φ.rayGenerator ρ)) ∈ Φ.extCone :=
  PointedCone.subset_hull (Set.mem_insert_of_mem _ ⟨ρ, rfl⟩)

/-- Every element `(x₀, x) ∈ Φ.extSemigroup` maps into `Φ.extCone`. -/
theorem mem_extCone_of_mem_extSemigroup {Φ : Fan i} {x : ℤ × N} (hx : x ∈ Φ.extSemigroup) :
    ((x.1 : ℝ), i x.2) ∈ Φ.extCone := by
  refine AddSubmonoid.closure_induction (fun _ h ↦ by rcases h with rfl | ⟨_, rfl⟩ <;> simp)
    ?_ (fun _ _ _ _ ha hb ↦ by simpa [Int.cast_add, map_add] using add_mem ha hb) hx
  change (((0 : ℤ) : ℝ), i 0) ∈ Φ.extCone
  simp only [Int.cast_zero, map_zero]; exact zero_mem Φ.extCone

private lemma exists_nat_comb_of_isRegularCone {Φ : Fan i} {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) (hreg : IsRegularCone i σ) {x : N} (hx : i x ∈ σ) :
    ∃ c : {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} → ℕ,
      x = ∑ ρ : {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}, c ρ • Φ.rayGenerator ρ.val := by
  classical
  have _ := ToricRay.finite_of_fg (Φ.isToricCone hσ).fg
  let _ := Fintype.ofFinite (ToricRay σ)
  obtain ⟨l, b, hb⟩ := hreg.exists_basis_sum
  have hgen : ∀ r : ToricRay σ, b (Sum.inl r) = primitiveGenerator Φ.lattice (Φ.isToricCone hσ) r :=
    fun r ↦ (hb r).eq_primitiveGenerator Φ.lattice (Φ.isToricCone hσ)
  have hx_hull : i x ∈ PointedCone.hull ℝ
      ((fun r : ToricRay σ ↦ i (b (Sum.inl r))) '' Set.univ) := by
    rw [Set.image_univ, show (Set.range fun r : ToricRay σ ↦ i (b (Sum.inl r))) =
        (i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨σ, hσ⟩} by
      ext v; simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
      exact ⟨fun ⟨r, hr⟩ ↦ ⟨Ray.ofToricRay Φ ⟨σ, hσ⟩ r, Ray.toCone_ofToricRay_le Φ ⟨σ, hσ⟩ r,
        by rw [Φ.rayGenerator_ofToricRay ⟨σ, hσ⟩ r, ← hgen r, hr]⟩,
        fun ⟨ρ, hρ, hρv⟩ ↦ ⟨ρ.toToricRay Φ ⟨σ, hσ⟩ hρ,
          by rw [hgen, Φ.primitiveGenerator_toToricRay ⟨σ, hσ⟩ ρ hρ, hρv]⟩⟩,
      Φ.hull_rayGenerator_eq_cone ⟨σ, hσ⟩]
    exact hx
  obtain ⟨α, _, hα0, hα_eq⟩ := PointedCone.mem_hull_image_iff_linearCombination.1 hx_hull
  let β : ToricRay σ ⊕ Fin l → ℝ := Sum.elim (fun r ↦ α r) (fun _ ↦ 0)
  have hcomb : ∑ k : ToricRay σ ⊕ Fin l, ((b.repr x k : ℤ) : ℝ) • i (b k) =
      ∑ k : ToricRay σ ⊕ Fin l, β k • i (b k) := by
    have hlhs : ∑ k : ToricRay σ ⊕ Fin l, ((b.repr x k : ℤ) : ℝ) • i (b k) = i x := by
      conv_rhs => rw [← b.sum_repr x]
      rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
        change ((b.repr x k : ℤ) : ℝ) • i (b k) = i (b.repr x k • b k)
        rw [map_zsmul, Int.cast_smul_eq_zsmul]
    rw [hlhs, Fintype.sum_sum_type]
    simp only [β, Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, add_zero]
    rw [← hα_eq, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype α (fun r c ↦ c • i (b (Sum.inl r))) (fun _ ↦ zero_smul _ _)]
  have hcoord : ∀ k, ((b.repr x k : ℤ) : ℝ) = β k :=
    Fintype.linearIndependent_iffₛ.1 (Φ.lattice.linearIndependent_basis b) _ _ hcomb
  have hnonneg : ∀ r : ToricRay σ, 0 ≤ b.repr x (Sum.inl r) := fun r ↦ by
    have h := hcoord (Sum.inl r); simp only [β, Sum.elim_inl] at h; exact_mod_cast h.symm ▸ hα0 r
  have hzero : ∀ j : Fin l, b.repr x (Sum.inr j) = 0 := fun j ↦ by
    have h := hcoord (Sum.inr j); simp only [β, Sum.elim_inr] at h; exact_mod_cast h
  have hx_sum : x = ∑ r : ToricRay σ, (b.repr x (Sum.inl r)).toNat • b (Sum.inl r) := by
    conv_lhs => rw [← b.sum_repr x]
    rw [Fintype.sum_sum_type,
      show ∑ j : Fin l, b.repr x (Sum.inr j) • b (Sum.inr j) = 0 from
        Finset.sum_eq_zero fun j _ ↦ by rw [hzero j, zero_smul], add_zero]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← natCast_zsmul, Int.toNat_of_nonneg (hnonneg r)]
  let e := Φ.rayEquiv ⟨σ, hσ⟩
  have hbe : ∀ ρ : {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}, b (Sum.inl (e ρ)) = Φ.rayGenerator ρ.val :=
    fun ρ ↦ by rw [hgen (e ρ), rayEquiv_apply, Φ.primitiveGenerator_toToricRay ⟨σ, hσ⟩ ρ.val
        ρ.property]
  refine ⟨fun ρ ↦ (b.repr x (Sum.inl (e ρ))).toNat, ?_⟩
  conv_lhs => rw [hx_sum, ← e.sum_comp (fun r ↦ (b.repr x (Sum.inl r)).toNat • b (Sum.inl r))]
  exact Finset.sum_congr rfl fun ρ _ ↦ by rw [hbe ρ]

private lemma extFunctional_nonneg_on_extCone {Φ : Fan i} {m : N →+ ℤ}
    (hm : ∀ ρ : Φ.Ray, -1 ≤ m (Φ.rayGenerator ρ)) {p : ℝ × V} (hp : p ∈ Φ.extCone) :
    0 ≤ p.1 + Φ.lattice.realCharacter m p.2 := by
  let φ : Module.Dual ℝ (ℝ × V) :=
    LinearMap.fst ℝ ℝ V + (Φ.lattice.realCharacter m).comp (LinearMap.snd ℝ ℝ V)
  have hdual : φ ∈ PointedCone.dual (Module.Dual.eval ℝ (ℝ × V)) Φ.extCone := by
    rw [extCone_def, PointedCone.dual_hull]
    rintro q (rfl | ⟨ρ, rfl⟩)
    · simp [φ]
    · simp only [Module.Dual.eval_apply, LinearMap.add_apply, LinearMap.fst_apply,
        LinearMap.comp_apply, LinearMap.snd_apply, Φ.lattice.realCharacter_apply, φ]
      have : (-1 : ℝ) ≤ (m (Φ.rayGenerator ρ) : ℝ) := by exact_mod_cast hm ρ
      linarith
  exact hdual hp

private lemma isWeakFano_exists_comb_character {Φ : Fan i} (hΦ : Φ.IsWeakFano) (x : N) :
    ∃ (σ : PointedCone ℝ V) (hσ : σ ∈ Φ.cones)
      (c : {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} → ℕ) (m : N →+ ℤ),
      x = ∑ ρ, c ρ • Φ.rayGenerator ρ.val ∧
      m x = -∑ ρ, (c ρ : ℤ) ∧
      (∀ ρ : Φ.Ray, -1 ≤ m (Φ.rayGenerator ρ)) := by
  obtain ⟨σ, hσ, hxσ⟩ := Φ.isComplete_iff.1 hΦ.isComplete (i x)
  obtain ⟨c, hcx⟩ := exists_nat_comb_of_isRegularCone hσ (Fan.isRegular_iff.1 hΦ.isRegular σ hσ) hxσ
  obtain ⟨m, hmeq, hmge⟩ := (Φ.isWeakFano_iff_exists_character.1 hΦ).2.2 σ hσ
  refine ⟨σ, hσ, c, m, hcx, ?_, hmge⟩
  rw [hcx, map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun ρ _ ↦ by
    rw [map_nsmul, hmeq ρ.val ρ.property, nsmul_eq_mul, mul_neg_one]

private lemma mem_extSemigroup_of_comb_and_le {Φ : Fan i} {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones)
    {c : {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩} → ℕ} {x₀ : ℤ} {x : N}
    (hcx : x = ∑ ρ : {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}, c ρ • Φ.rayGenerator ρ.val)
    (hdiff : 0 ≤ x₀ - ∑ ρ : {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}, (c ρ : ℤ)) :
    (x₀, x) ∈ Φ.extSemigroup := by
  let k : ℕ := (x₀ - ∑ ρ : {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}, (c ρ : ℤ)).toNat
  rw [show (x₀, x) = k • ((1 : ℤ), (0 : N)) +
      ∑ ρ : {r : Φ.Ray // r.toCone ≤ ⟨σ, hσ⟩}, c ρ • ((1 : ℤ), Φ.rayGenerator ρ.val) by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, mul_one, Prod.fst_sum, nsmul_eq_mul, k,
        Int.toNat_of_nonneg hdiff, sub_add_cancel]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Prod.snd_sum, hcx]]
  exact add_mem (nsmul_mem Φ.one_zero_mem_extSemigroup k)
    (sum_mem fun ρ _ ↦ nsmul_mem (Φ.one_rayGenerator_mem_extSemigroup ρ.val) (c ρ))

/-- Saturation of the extended semigroup for weak Fano fans: every `(x₀, x) ∈ ℤ × N` mapping into
`Φ.extCone` belongs to `Φ.extSemigroup`. -/
theorem IsWeakFano.mem_extSemigroup_of_mem_extCone {Φ : Fan i} (hΦ : Φ.IsWeakFano)
    {x₀ : ℤ} {x : N} (hx : ((x₀ : ℝ), i x) ∈ Φ.extCone) : (x₀, x) ∈ Φ.extSemigroup := by
  obtain ⟨σ, hσ, c, m, hcx, hmx, hmge⟩ := isWeakFano_exists_comb_character hΦ x
  have hnonneg : (0 : ℝ) ≤ (x₀ : ℝ) + (m x : ℝ) := by
    simpa [Φ.lattice.realCharacter_apply] using extFunctional_nonneg_on_extCone hmge hx
  have hZ : 0 ≤ x₀ + m x := by exact_mod_cast hnonneg
  exact mem_extSemigroup_of_comb_and_le hσ hcx (by rw [hmx] at hZ; omega)

/-- For a weak Fano fan `Φ`, lattice membership in `Φ.extSemigroup` coincides with `Φ.extCone`. -/
theorem IsWeakFano.mem_extSemigroup_iff_mem_extCone {Φ : Fan i} (hΦ : Φ.IsWeakFano)
    (x : ℤ × N) : x ∈ Φ.extSemigroup ↔ ((x.1 : ℝ), i x.2) ∈ Φ.extCone :=
  ⟨Φ.mem_extCone_of_mem_extSemigroup, fun hx ↦ hΦ.mem_extSemigroup_of_mem_extCone hx⟩

/-- For a weak Fano fan `Φ`, `Φ.extSemigroup` is saturated under positive natural multiples. -/
theorem IsWeakFano.nsmulSaturated_extSemigroup {Φ : Fan i} (hΦ : Φ.IsWeakFano) :
    Φ.extSemigroup.NSMulSaturated := fun k x hkx ↦ by
  rcases eq_or_ne k 0 with rfl | hk
  · exact Or.inl rfl
  · refine Or.inr (hΦ.mem_extSemigroup_of_mem_extCone ?_)
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
    have hsmul := Φ.extCone.smul_mem (inv_nonneg.2 hkpos.le) (Φ.mem_extCone_of_mem_extSemigroup hkx)
    rwa [show ((k : ℝ)⁻¹) • (((k • x).1 : ℝ), i (k • x).2) = ((x.1 : ℝ), i x.2) by
      ext
      · simp [Prod.smul_fst, inv_mul_cancel_left₀ hkpos.ne']
      · change (k : ℝ)⁻¹ • i (k • x.2) = i x.2
        rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ k (i x.2), inv_smul_smul₀ hkpos.ne']] at hsmul

/-- For a weak Fano fan `Φ`, `Φ.extSemigroup` is a normal additive commutative monoid. -/
theorem IsWeakFano.isNormalAddMonoid_extSemigroup {Φ : Fan i} (hΦ : Φ.IsWeakFano) :
    IsNormalAddMonoid Φ.extSemigroup := by
  rw [AddSubmonoid.isNormalAddMonoid_iff,
    AddSubmonoid.nsmulSaturation_eq_self hΦ.nsmulSaturated_extSemigroup, inf_eq_left]
  exact fun _ hx ↦ AddSubgroup.subset_closure hx

private lemma hasUniqueDiv_extSemigroup (Φ : Fan i) : HasUniqueDiv Φ.extSemigroup := by
  have hN : HasUniqueDiv N := ⟨fun n hn a b hab ↦ Φ.lattice.injective <|
    smul_right_injective V (Nat.cast_ne_zero.2 hn : (n : ℝ) ≠ 0) (by
      have hab' : n • a = n • b := hab
      change (n : ℝ) • i a = (n : ℝ) • i b
      rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_nsmul, hab'])⟩
  have hprod : HasUniqueDiv (ℤ × N) := ⟨fun n hn a b hab ↦ Prod.ext
    (mul_left_cancel₀ (Nat.cast_ne_zero.2 hn) (by simpa [nsmul_eq_mul] using congrArg Prod.fst hab))
    (hN.nsmul_right_injective hn (congrArg Prod.snd hab))⟩
  exact ⟨fun n hn a b hab ↦ Subtype.ext (hprod.nsmul_right_injective hn (congrArg Subtype.val hab))⟩

/-- For a weak Fano fan `Φ` and any integrally closed domain `k`,
`AddMonoidAlgebra k Φ.extSemigroup` is integrally closed. -/
theorem IsWeakFano.isIntegrallyClosed_addMonoidAlgebra_extSemigroup {Φ : Fan i} (hΦ : Φ.IsWeakFano)
    (k : Type*) [CommRing k] [IsDomain k] [IsIntegrallyClosed k] :
    IsIntegrallyClosed (AddMonoidAlgebra k Φ.extSemigroup) := by
  have _ : HasUniqueDiv Φ.extSemigroup := hasUniqueDiv_extSemigroup Φ
  have _ : IsNormalAddMonoid Φ.extSemigroup := hΦ.isNormalAddMonoid_extSemigroup
  exact (AddMonoidAlgebra.isIntegrallyClosed_iff (R := k) (M := Φ.extSemigroup)).2
    ⟨inferInstance, inferInstance⟩

private lemma exists_nonneg_ray_comb_of_isComplete {Φ : Fan i} (hcomp : Φ.IsComplete) (v : V) :
    ∃ α : Φ.Ray → ℝ, (∀ ρ, 0 ≤ α ρ) ∧ ∑ ρ : Φ.Ray, α ρ • i (Φ.rayGenerator ρ) = v := by
  classical
  obtain ⟨σ, hσ, hvσ⟩ := Φ.isComplete_iff.1 hcomp v
  have hv_hull : v ∈ PointedCone.hull ℝ
      ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ ⟨σ, hσ⟩}) := by
    rwa [Φ.hull_rayGenerator_eq_cone ⟨σ, hσ⟩]
  obtain ⟨c, _, hc0, hcv⟩ := PointedCone.mem_hull_image_iff_linearCombination.1 hv_hull
  exact ⟨fun ρ ↦ c ρ, hc0,
    by simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hcv⟩

section TopologicalInterior

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]

/-- For any complete fan `Φ`, `(1, 0)` lies in the topological interior of `Φ.extCone`. -/
theorem IsComplete.one_zero_mem_interior_extCone {Φ : Fan i} (hcomp : Φ.IsComplete) :
    ((1 : ℝ), (0 : V)) ∈ interior (Φ.extCone : Set (ℝ × V)) := by
  classical
  have _ := Φ.lattice.free; have _ := Φ.lattice.finite; have _ := Φ.lattice.finiteDimensional
  let B : Module.Basis (Fin (Module.finrank ℤ N)) ℝ V :=
    Φ.lattice.isBaseChange.basis (Module.finBasis ℤ N)
  choose αp hαp0 hαp using fun j ↦ exists_nonneg_ray_comb_of_isComplete hcomp (B j)
  choose αm hαm0 hαm using fun j ↦ exists_nonneg_ray_comb_of_isComplete hcomp (-B j)
  let C : Fin (Module.finrank ℤ N) → ℝ :=
    fun j ↦ max (∑ ρ : Φ.Ray, αp j ρ) (∑ ρ : Φ.Ray, αm j ρ)
  let M : ℝ := (∑ j, C j) + 1
  have hM0 : 0 < M := by
    have : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ ↦
      le_trans (Finset.sum_nonneg fun ρ _ ↦ hαp0 j ρ) (le_max_left _ _)
    linarith
  let U : Set (ℝ × V) :=
    {p | (1 / 2 : ℝ) < p.1} ∩
      ⋂ j : Fin (Module.finrank ℤ N), {p | |B.repr p.2 j| < 1 / (2 * M)}
  refine mem_interior.2 ⟨U, ?_, IsOpen.inter (isOpen_lt continuous_const continuous_fst)
    (isOpen_iInter_of_finite fun j ↦
      isOpen_lt (((B.coord j).continuous_of_finiteDimensional).comp continuous_snd).abs
        continuous_const),
    ⟨by norm_num, Set.mem_iInter.2 fun j ↦ by
      simp only [Set.mem_ofPred_eq, map_zero, FunLike.coe_zero, Pi.zero_apply, abs_zero]
      positivity⟩⟩
  rintro ⟨t, v⟩ ⟨ht, hv⟩
  have hvj : ∀ j, |B.repr v j| < 1 / (2 * M) := fun j ↦ Set.mem_iInter.1 hv j
  let α : Fin (Module.finrank ℤ N) → Φ.Ray → ℝ :=
    fun j ↦ if 0 ≤ B.repr v j then αp j else αm j
  have hα0 : ∀ j ρ, 0 ≤ α j ρ := fun j ρ ↦ by
    dsimp [α]; split_ifs <;> [exact hαp0 j ρ; exact hαm0 j ρ]
  have hαs : ∀ j, |B.repr v j| • ∑ ρ, α j ρ • i (Φ.rayGenerator ρ) = B.repr v j • B j := fun j ↦ by
    dsimp [α]; split_ifs with h
    · rw [hαp j, abs_of_nonneg h]
    · rw [hαm j, abs_of_neg (lt_of_not_ge h), smul_neg, neg_smul, neg_neg]
  let wt : Fin (Module.finrank ℤ N) → ℝ := fun j ↦ |B.repr v j| * ∑ ρ : Φ.Ray, α j ρ
  have hterm : ∀ j, (wt j, B.repr v j • B j) ∈ Φ.extCone := fun j ↦ by
    rw [show (wt j, B.repr v j • B j) =
        ∑ ρ : Φ.Ray, (|B.repr v j| * α j ρ) • ((1 : ℝ), i (Φ.rayGenerator ρ)) by
      ext
      · simp [wt, Prod.fst_sum, Finset.mul_sum]
      · rw [← hαs j, Prod.snd_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun ρ _ ↦ by simp [mul_smul]]
    exact Submodule.sum_mem _ fun ρ _ ↦
      Φ.extCone.smul_mem (mul_nonneg (abs_nonneg _) (hα0 j ρ)) (Φ.one_rayGenerator_mem_extCone ρ)
  have hwt_le : ∑ j, wt j ≤ 1 / 2 := by
    have h1 : ∀ j, wt j ≤ (1 / (2 * M)) * C j := fun j ↦ by
      refine mul_le_mul (hvj j).le ?_ (Finset.sum_nonneg fun ρ _ ↦ hα0 j ρ) (by positivity)
      dsimp [α, C]; split_ifs <;> linarith [le_max_left (∑ ρ, αp j ρ) (∑ ρ, αm j ρ),
        le_max_right (∑ ρ, αp j ρ) (∑ ρ, αm j ρ)]
    calc
      ∑ j, wt j ≤ ∑ j, (1 / (2 * M)) * C j := Finset.sum_le_sum fun j _ ↦ h1 j
      _ = (1 / (2 * M)) * ∑ j, C j := by rw [Finset.mul_sum]
      _ ≤ (1 / (2 * M)) * M :=
        mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) (by positivity)
      _ = 1 / 2 := by field_simp [hM0.ne']
  have ht' : (1 / 2 : ℝ) < t := ht
  rw [show (t, v) = (t - ∑ j, wt j) • ((1 : ℝ), (0 : V)) + ∑ j, (wt j, B.repr v j • B j) by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, B.sum_repr v]]
  exact add_mem (Φ.extCone.smul_mem (by linarith) Φ.one_zero_mem_extCone)
    (Submodule.sum_mem _ fun j _ ↦ hterm j)

/-- **Gorenstein lattice interior shift** for weak Fano fans: `(x₀, x) ∈ ℤ × N` maps into
`interior (Φ.extCone : Set (ℝ × V))` iff `(x₀, x) ∈ (1, 0) + Φ.extSemigroup`. -/
theorem IsWeakFano.mem_interior_extCone_iff_exists_add_one_zero {Φ : Fan i} (hΦ : Φ.IsWeakFano)
    (x₀ : ℤ) (x : N) :
    ((x₀ : ℝ), i x) ∈ interior (Φ.extCone : Set (ℝ × V)) ↔
      ∃ y ∈ Φ.extSemigroup, (x₀, x) = ((1 : ℤ), (0 : N)) + y := by
  constructor
  · intro hint
    obtain ⟨σ, hσ, c, m, hcx, hmx, hmge⟩ := isWeakFano_exists_comb_character hΦ x
    have hnhds : (fun t : ℝ ↦ ((x₀ : ℝ), i x) - t • ((1 : ℝ), (0 : V))) ⁻¹'
        interior (Φ.extCone : Set (ℝ × V)) ∈ nhds (0 : ℝ) :=
      (continuous_const.sub (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
        (by simpa using isOpen_interior.mem_nhds hint)
    obtain ⟨ε, hεpos, hεball⟩ := Metric.mem_nhds_iff.1 hnhds
    have hmem : ((x₀ : ℝ), i x) - (ε / 2) • ((1 : ℝ), (0 : V)) ∈ Φ.extCone :=
      interior_subset (hεball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hεpos)]; linarith))
    have hnonneg := extFunctional_nonneg_on_extCone hmge hmem
    simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, mul_one, Prod.snd_sub, Prod.smul_snd,
      smul_zero, sub_zero, Φ.lattice.realCharacter_apply] at hnonneg
    have hpos_int : 0 < x₀ + m x := by
      exact_mod_cast (by linarith [half_pos hεpos] : (0 : ℝ) < (x₀ : ℝ) + (m x : ℝ))
    exact ⟨(x₀ - 1, x), mem_extSemigroup_of_comb_and_le hσ hcx (by rw [hmx] at hpos_int; omega),
      by ext <;> simp⟩
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨U, hU_sub, hU_open, h10U⟩ := mem_interior.1 hΦ.isComplete.one_zero_mem_interior_extCone
    have h1 : x₀ = 1 + y.1 := congrArg Prod.fst hxy
    have h2 : x = y.2 := by simpa using congrArg Prod.snd hxy
    rw [show ((x₀ : ℝ), i x) = ((1 : ℝ), (0 : V)) + ((y.1 : ℝ), i y.2) by ext <;> simp [h1, h2]]
    exact mem_interior.2 ⟨(fun p ↦ p + ((y.1 : ℝ), i y.2)) '' U,
      fun _ ⟨u, hu, hu_eq⟩ ↦ hu_eq ▸ add_mem (hU_sub hu) (Φ.mem_extCone_of_mem_extSemigroup hy),
      (Homeomorph.addRight ((y.1 : ℝ), i y.2)).isOpenMap U hU_open, ⟨_, h10U, rfl⟩⟩

end TopologicalInterior

end ExtendedSemigroupAndInterior

/-! ### 3. Primitive Collections, Stanley–Reisner Ideal, and Fano Newton Non-Degeneracy -/

section PrimitiveCollectionAndNewtonNonDegeneracy

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- A finite set `P` of rays of `Φ` is a *primitive collection* when its rays do not lie in any
common cone of `Φ`, while every proper subset of `P` does. -/
def IsPrimitiveCollection (Φ : Fan i) (P : Finset Φ.Ray) : Prop :=
  (¬ ∃ σ ∈ Φ.cones, ∀ ρ ∈ P, ρ.toCone.val ≤ σ) ∧
    ∀ Q : Finset Φ.Ray, Q ⊂ P → ∃ σ ∈ Φ.cones, ∀ ρ ∈ Q, ρ.toCone.val ≤ σ

/-- Definitional unfolding of `Fan.IsPrimitiveCollection`. -/
theorem isPrimitiveCollection_def (Φ : Fan i) (P : Finset Φ.Ray) :
    Φ.IsPrimitiveCollection P ↔
      (¬ ∃ σ ∈ Φ.cones, ∀ ρ ∈ P, ρ.toCone.val ≤ σ) ∧
        ∀ Q : Finset Φ.Ray, Q ⊂ P → ∃ σ ∈ Φ.cones, ∀ ρ ∈ Q, ρ.toCone.val ≤ σ := Iff.rfl

@[grind =] theorem isPrimitiveCollection_iff (Φ : Fan i) (P : Finset Φ.Ray) :
    Φ.IsPrimitiveCollection P ↔
      (¬ ∃ σ ∈ Φ.cones, ∀ ρ ∈ P, ρ.toCone.val ≤ σ) ∧
        ∀ Q : Finset Φ.Ray, Q ⊂ P → ∃ σ ∈ Φ.cones, ∀ ρ ∈ Q, ρ.toCone.val ≤ σ := Iff.rfl

/-- On a nonempty fan, every primitive collection is nonempty. -/
theorem IsPrimitiveCollection.nonempty {Φ : Fan i} [Nonempty Φ.cones] {P : Finset Φ.Ray}
    (hP : Φ.IsPrimitiveCollection P) : P.Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨σ₀⟩ := ‹Nonempty Φ.cones›
  exact hP.1 ⟨σ₀.val, σ₀.property, fun ρ hρ ↦ (Finset.notMem_empty ρ (hemp ▸ hρ)).elim⟩

/-- On a nonempty fan, every primitive collection has at least two rays. -/
theorem IsPrimitiveCollection.two_le_card {Φ : Fan i} [Nonempty Φ.cones] {P : Finset Φ.Ray}
    (hP : Φ.IsPrimitiveCollection P) : 2 ≤ P.card := by
  by_contra hlt
  have h1 : P.card = 1 := by have := Finset.card_pos.2 hP.nonempty; omega
  obtain ⟨ρ, rfl⟩ := Finset.card_eq_one.1 h1
  exact hP.1 ⟨ρ.toCone.val, ρ.toCone.property, fun _ hν ↦ (Finset.mem_singleton.1 hν) ▸ le_rfl⟩

/-- The *Stanley–Reisner ideal* `SR_R(Φ) ⊆ MvPolynomial Φ.Ray R` generated by squarefree monomials
of primitive collections of `Φ`. -/
noncomputable def stanleyReisnerIdeal (Φ : Fan i) (R : Type*) [CommSemiring R] :
    Ideal (MvPolynomial Φ.Ray R) :=
  Ideal.span ((fun P : Finset Φ.Ray ↦ ∏ ρ ∈ P, (MvPolynomial.X ρ : MvPolynomial Φ.Ray R)) ''
    {P : Finset Φ.Ray | Φ.IsPrimitiveCollection P})

/-- Definitional unfolding of `Φ.stanleyReisnerIdeal R`. -/
theorem stanleyReisnerIdeal_def (Φ : Fan i) (R : Type*) [CommSemiring R] :
    Φ.stanleyReisnerIdeal R =
      Ideal.span ((fun P : Finset Φ.Ray ↦ ∏ ρ ∈ P, (MvPolynomial.X ρ : MvPolynomial Φ.Ray R)) ''
        {P : Finset Φ.Ray | Φ.IsPrimitiveCollection P}) := (rfl)

private lemma exists_primitiveCollection_subset {Φ : Fan i} {S : Finset Φ.Ray}
    (hS : ¬ ∃ σ ∈ Φ.cones, ∀ ρ ∈ S, ρ.toCone.val ≤ σ) :
    ∃ P ⊆ S, Φ.IsPrimitiveCollection P := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    by_cases hprop : ∀ Q : Finset Φ.Ray, Q ⊂ S → ∃ σ ∈ Φ.cones, ∀ ρ ∈ Q, ρ.toCone.val ≤ σ
    · exact ⟨S, Finset.Subset.rfl, hS, hprop⟩
    · rw [not_forall] at hprop; obtain ⟨Q, hQ⟩ := hprop; rw [Classical.not_imp] at hQ
      obtain ⟨P, hPQ, hP⟩ := ih Q.card (hn ▸ Finset.card_lt_card hQ.1) hQ.2 rfl
      exact ⟨P, hPQ.trans hQ.1.subset, hP⟩

/-- `Φ.stanleyReisnerIdeal R` coincides with the ideal generated by `∏ ρ ∈ S, X ρ` over *all* ray
subsets `S` not contained in any cone of `Φ`. -/
theorem stanleyReisnerIdeal_eq_span_not_cone (Φ : Fan i) (R : Type*) [CommSemiring R] :
    Φ.stanleyReisnerIdeal R =
      Ideal.span ((fun S : Finset Φ.Ray ↦ ∏ ρ ∈ S, (MvPolynomial.X ρ : MvPolynomial Φ.Ray R)) ''
        {S : Finset Φ.Ray | ¬ ∃ σ ∈ Φ.cones, ∀ ρ ∈ S, ρ.toCone.val ≤ σ}) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [stanleyReisnerIdeal_def, Ideal.span_le]
    rintro _ ⟨P, hP, rfl⟩; exact Ideal.subset_span ⟨P, hP.1, rfl⟩
  · rw [Ideal.span_le]; rintro _ ⟨S, hS, rfl⟩
    obtain ⟨P, hPS, hP⟩ := exists_primitiveCollection_subset hS
    dsimp only; rw [← Finset.prod_sdiff hPS]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨P, hP, rfl⟩)

/-- **Logarithmic Newton non-degeneracy on regular cones**: over any nontrivial commutative ring
`k`, for any nonempty set `S` of rays of a regular cone `σ ∈ Φ.cones`, any `lam : Φ.Ray → kˣ`, and
any torus point `y : Multiplicative N →* kˣ`, some logarithmic derivative
`∑_{ρ ∈ S} m(u_ρ) λ_ρ y^{u_ρ}` is nonzero. -/
theorem exists_character_sum_ne_zero_of_isRegularCone {Φ : Fan i} {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ.cones) (hreg : IsRegularCone i σ) {S : Finset Φ.Ray} (hSne : S.Nonempty)
    (hS : ∀ ρ ∈ S, ρ.toCone ≤ ⟨σ, hσ⟩) {k : Type*} [CommRing k] [Nontrivial k]
    (lam : Φ.Ray → kˣ) (y : Multiplicative N →* kˣ) :
    ∃ m : N →+ ℤ,
      ∑ ρ ∈ S, (m (Φ.rayGenerator ρ) : k) * (lam ρ : k) *
        (y (Multiplicative.ofAdd (Φ.rayGenerator ρ)) : k) ≠ 0 := by
  classical
  obtain ⟨ρ₀, hρ₀⟩ := hSne; obtain ⟨l, b, hb⟩ := hreg.exists_basis_sum
  let r₀ : ToricRay σ := ρ₀.toToricRay Φ ⟨σ, hσ⟩ (hS ρ₀ hρ₀)
  refine ⟨(b.coord (Sum.inl r₀)).toAddMonoidHom, ?_⟩
  have hterm : ∀ ρ ∈ S,
      (((b.coord (Sum.inl r₀)).toAddMonoidHom (Φ.rayGenerator ρ) : ℤ) : k) * (lam ρ : k) *
        (y (Multiplicative.ofAdd (Φ.rayGenerator ρ)) : k) =
      if ρ = ρ₀ then (lam ρ₀ : k) * (y (Multiplicative.ofAdd (Φ.rayGenerator ρ₀)) : k) else 0 := by
    intro ρ hρ
    let r : ToricRay σ := ρ.toToricRay Φ ⟨σ, hσ⟩ (hS ρ hρ)
    have hgen : Φ.rayGenerator ρ = b (Sum.inl r) := by
      rw [← Φ.primitiveGenerator_toToricRay ⟨σ, hσ⟩ ρ (hS ρ hρ)]
      exact ((hb r).eq_primitiveGenerator Φ.lattice (Φ.isToricCone hσ)).symm
    have hcoord : (b.coord (Sum.inl r₀)).toAddMonoidHom (Φ.rayGenerator ρ) =
        if ρ = ρ₀ then 1 else 0 := by
      change b.coord (Sum.inl r₀) (Φ.rayGenerator ρ) = _
      rw [hgen, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases heq : ρ = ρ₀
      · subst heq; simp [r, r₀]
      · have hrne : r ≠ r₀ := fun h ↦ heq <| Subtype.ext <| Subtype.ext <| by
          simpa only [r, r₀, Ray.toPointedCone_toToricRay] using congrArg ToricRay.toPointedCone h
        simp [heq, hrne.symm]
    rw [hcoord]; split_ifs with h <;> [subst h; skip] <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S ρ₀]; simp only [hρ₀, ↓reduceIte]
  exact Units.ne_zero (lam ρ₀ * y (Multiplicative.ofAdd (Φ.rayGenerator ρ₀)))

/-- **Fano Newton non-degeneracy**: for a Fano fan `Φ`, every nonempty subset `S` of rays on the
anticanonical face `{ρ | m₀ (u_ρ) = -1}` of a maximal cone `σ` has no torus critical points. -/
theorem IsFano.exists_character_sum_ne_zero_of_face {Φ : Fan i} (hΦ : Φ.IsFano)
    {σ : PointedCone ℝ V} (hσ : Maximal (· ∈ Φ.cones) σ) {m₀ : N →+ ℤ}
    (hm₀_lt : ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ ⟨σ, hσ.prop⟩ → -1 < m₀ (Φ.rayGenerator ρ))
    {S : Finset Φ.Ray} (hSne : S.Nonempty) (hS : ∀ ρ ∈ S, m₀ (Φ.rayGenerator ρ) = -1)
    {k : Type*} [CommRing k] [Nontrivial k]
    (lam : Φ.Ray → kˣ) (y : Multiplicative N →* kˣ) :
    ∃ m : N →+ ℤ,
      ∑ ρ ∈ S, (m (Φ.rayGenerator ρ) : k) * (lam ρ : k) *
        (y (Multiplicative.ofAdd (Φ.rayGenerator ρ)) : k) ≠ 0 := by
  refine exists_character_sum_ne_zero_of_isRegularCone hσ.prop
    (Fan.isRegular_iff.1 hΦ.isRegular σ hσ.prop) hSne (fun ρ hρ ↦ ?_) lam y
  by_contra hnot; have hlt := hm₀_lt ρ hnot; rw [hS ρ hρ] at hlt; exact lt_irrefl _ hlt

end PrimitiveCollectionAndNewtonNonDegeneracy

end Fan

/-! ### 4. Normalized Pyramid Volume Identity -/

section PyramidVolume

open MeasureTheory
open scoped Pointwise

/-- The pyramid over `K ⊆ Fin n → ℝ` with apex `0` and base `{1} × K` in `ℝ × (Fin n → ℝ)`. -/
def pyramid {n : ℕ} (K : Set (Fin n → ℝ)) : Set (ℝ × (Fin n → ℝ)) :=
  convexHull ℝ (insert (0 : ℝ × (Fin n → ℝ)) (({1} : Set ℝ) ×ˢ K))

/-- Definitional unfolding of `pyramid`. -/
theorem pyramid_def {n : ℕ} (K : Set (Fin n → ℝ)) :
    pyramid K = convexHull ℝ (insert (0 : ℝ × (Fin n → ℝ)) (({1} : Set ℝ) ×ˢ K)) := (rfl)

/-- For a nonempty convex `K ⊆ Fin n → ℝ`, `pyramid K` equals `{(t, t • y) | t ∈ [0, 1], y ∈ K}`.
-/
theorem pyramid_eq_setOf_smul {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : Convex ℝ K) (hne : K.Nonempty) :
    pyramid K = {p : ℝ × (Fin n → ℝ) | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ K, p = (t, t • y)} := by
  refine Set.Subset.antisymm (convexHull_min ?_ ?_) ?_
  · rintro p (rfl | ⟨ht, hy⟩)
    · obtain ⟨y₀, hy₀⟩ := hne; exact ⟨0, ⟨le_rfl, zero_le_one⟩, y₀, hy₀, by ext <;> simp⟩
    · rw [Set.mem_singleton_iff] at ht
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, p.2, hy, Prod.ext ht (by simp)⟩
  · rintro _ ⟨t₁, ht₁, y₁, hy₁, rfl⟩ _ ⟨t₂, ht₂, y₂, hy₂, rfl⟩ a b ha hb hab
    set t : ℝ := a * t₁ + b * t₂
    have ht0 : 0 ≤ t := add_nonneg (mul_nonneg ha ht₁.1) (mul_nonneg hb ht₂.1)
    have ht1 : t ≤ 1 := by
      have := add_le_add (mul_le_mul_of_nonneg_left ht₁.2 ha) (mul_le_mul_of_nonneg_left ht₂.2 hb)
      linarith
    rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
    · have h1 : a * t₁ = 0 := by linarith [mul_nonneg ha ht₁.1, mul_nonneg hb ht₂.1]
      have h2 : b * t₂ = 0 := by linarith [mul_nonneg ha ht₁.1, mul_nonneg hb ht₂.1]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, y₁, hy₁, by ext <;> simp [smul_smul, h1, h2]⟩
    · refine ⟨t, ⟨ht0, ht1⟩, (a * t₁ / t) • y₁ + (b * t₂ / t) • y₂,
        hK hy₁ hy₂ (div_nonneg (mul_nonneg ha ht₁.1) ht0)
          (div_nonneg (mul_nonneg hb ht₂.1) ht0) (by rw [← add_div, div_self ht_pos.ne']), ?_⟩
      ext j
      · simp [t]
      · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [ht_pos.ne']
  · rintro _ ⟨t, ht, y, hy, rfl⟩
    have h0 : (0 : ℝ × (Fin n → ℝ)) ∈ pyramid K := subset_convexHull ℝ _ (Set.mem_insert _ _)
    have h1 : ((1 : ℝ), y) ∈ pyramid K :=
      subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨Set.mem_singleton 1, hy⟩)
    change (t, t • y) ∈ convexHull ℝ _
    simpa [smul_zero] using convex_convexHull ℝ _ h0 h1 (sub_nonneg.2 ht.2) ht.1 (by ring)

/-- Taking the pyramid over `convexHull ℝ s` equals `convexHull ℝ (insert 0 ({1} ×ˢ s))`. -/
theorem pyramid_convexHull_eq {n : ℕ} (s : Set (Fin n → ℝ)) :
    pyramid (convexHull ℝ s) =
      convexHull ℝ (insert (0 : ℝ × (Fin n → ℝ)) (({1} : Set ℝ) ×ˢ s)) := by
  let C := convexHull ℝ (insert (0 : ℝ × (Fin n → ℝ)) (({1} : Set ℝ) ×ˢ s))
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_mono (Set.insert_subset_insert (Set.prod_mono_right (subset_convexHull ℝ s))))
  rintro p (rfl | ⟨ht, hy⟩)
  · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
  · rw [Set.mem_singleton_iff] at ht
    let T : Set (Fin n → ℝ) := (fun y : Fin n → ℝ ↦ ((1 : ℝ), y)) ⁻¹' C
    have hconv : Convex ℝ T := fun x hx y hy a b ha hb hab ↦ by
      change ((1 : ℝ), a • x + b • y) ∈ C
      simpa [hab] using convex_convexHull ℝ _ hx hy ha hb hab
    have hsub : s ⊆ T := fun _ hy' ↦ subset_convexHull ℝ _
      (Set.mem_insert_of_mem _ (Set.mk_mem_prod (Set.mem_singleton 1) hy'))
    have hp2 : p.2 ∈ T := convexHull_min hsub hconv hy
    exact (Prod.ext ht.symm rfl : ((1 : ℝ), p.2) = p) ▸ hp2

/-- Volume formula for `pyramid K` when `K ⊆ Fin n → ℝ` is compact and convex. -/
theorem volume_pyramid_eq_of_isCompact_convex {n : ℕ} {K : Set (Fin n → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) :
    volume (pyramid K) = ENNReal.ofReal ((n + 1 : ℝ)⁻¹) * volume K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · rw [show pyramid (∅ : Set (Fin n → ℝ)) = {0} by simp [pyramid_def], measure_empty, mul_zero,
      Measure.volume_eq_prod, Measure.prod_apply (measurableSet_singleton _)]
    have hae : (fun t : ℝ ↦ volume (Prod.mk t ⁻¹' {(0 : ℝ × (Fin n → ℝ))})) =ᵐ[volume]
        fun _ ↦ 0 := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht
      rw [show Prod.mk t ⁻¹' {(0 : ℝ × (Fin n → ℝ))} = ∅ by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk_eq_zero,
          Set.mem_empty_iff_false, iff_false, not_and]; exact fun h _ ↦ ht h, measure_empty]
    rw [lintegral_congr_ae hae, lintegral_zero]
  · have hcomp_pyr : IsCompact (pyramid K) := by
      rw [show pyramid K =
          (fun p : ℝ × (Fin n → ℝ) ↦ (p.1, p.1 • p.2)) '' (Set.Icc (0 : ℝ) 1 ×ˢ K) by
        rw [pyramid_eq_setOf_smul hconv hne]
        ext q; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
        exact ⟨fun ⟨t, ht, y, hy, hq⟩ ↦ ⟨t, y, ⟨ht, hy⟩, hq.symm⟩,
          fun ⟨t, y, ⟨ht, hy⟩, hq⟩ ↦ ⟨t, ht, y, hy, hq.symm⟩⟩]
      exact (isCompact_Icc.prod hcomp).image
        (continuous_fst.prodMk (continuous_fst.smul continuous_snd))
    have hslice_pos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, Prod.mk t ⁻¹' pyramid K = t • K := fun t ht ↦ by
      rw [pyramid_eq_setOf_smul hconv hne]; ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_smul_set]
      exact ⟨fun ⟨_, _, y, hy, ht_eq, hx⟩ ↦ ⟨y, hy, ht_eq ▸ hx.symm⟩,
        fun ⟨y, hy, hx⟩ ↦ ⟨t, ⟨ht.1.le, ht.2⟩, y, hy, rfl, hx.symm⟩⟩
    have hslice_out : ∀ t ∉ Set.Icc (0 : ℝ) 1, Prod.mk t ⁻¹' pyramid K = ∅ := fun t ht ↦ by
      rw [pyramid_eq_setOf_smul hconv hne]; ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_empty_iff_false,
        iff_false, not_exists, not_and]
      rintro t' ht' y _ rfl _; exact ht ht'
    rw [Measure.volume_eq_prod, Measure.prod_apply hcomp_pyr.isClosed.measurableSet]
    have hae : (fun t : ℝ ↦ volume (Prod.mk t ⁻¹' pyramid K)) =ᵐ[volume]
        (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ ↦ ENNReal.ofReal (t ^ n) * volume K) := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht0
      by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
      · rw [Set.indicator_of_mem ht, hslice_pos t ht,
          Measure.addHaar_smul_of_nonneg volume ht.1.le K, Module.finrank_fin_fun]
      · rw [Set.indicator_of_notMem ht,
          hslice_out t fun ⟨h1, h2⟩ ↦ ht ⟨lt_of_le_of_ne h1 (Ne.symm ht0), h2⟩, measure_empty]
    have hpow : (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ n)) =
        ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
      have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] fun t : ℝ ↦ t ^ n := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact pow_nonneg ht.1.le n
      rw [← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop)) hnonneg,
        ← intervalIntegral.integral_of_le zero_le_one, integral_pow]; simp
    rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioc,
      lintegral_mul_const _ (by fun_prop), hpow]

/-- **Normalized pyramid volume identity** for any compact convex `K ⊆ Fin n → ℝ`:
`(n + 1)! • volume (pyramid K) = n! • volume K`. -/
theorem factorial_mul_volume_pyramid_eq_of_isCompact_convex {n : ℕ} {K : Set (Fin n → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) :
    (n + 1).factorial • volume (pyramid K) = n.factorial • volume K := by
  simp only [nsmul_eq_mul]
  rw [volume_pyramid_eq_of_isCompact_convex hcomp hconv, ← mul_assoc]; congr 1
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [show ((n + 1).factorial : ENNReal) = ENNReal.ofReal (n + 1 : ℝ) * (n.factorial : ENNReal) by
    rw [Nat.factorial_succ, Nat.cast_mul, ← ENNReal.ofReal_natCast (n + 1), Nat.cast_add,
      Nat.cast_one], mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]

/-- **Normalized pyramid volume identity** for any finite convex hull `convexHull ℝ s` in
`Fin n → ℝ`, with no measurability hypothesis needed. -/
theorem factorial_mul_volume_pyramid_convexHull_eq {n : ℕ} {s : Set (Fin n → ℝ)} (hs : s.Finite) :
    (n + 1).factorial • volume (pyramid (convexHull ℝ s)) =
      n.factorial • volume (convexHull ℝ s) :=
  factorial_mul_volume_pyramid_eq_of_isCompact_convex (hs.isCompact_convexHull ℝ)
    (convex_convexHull ℝ s)

end PyramidVolume

/-! ### 5. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section ConcreteWitnesses

/-- Positive witness for `HasPositiveRelation`: `![(1 : ℤ), -1]` satisfies `1 • 1 + 1 • (-1) = 0`.
-/
theorem hasPositiveRelation_finTwo_pmOne : HasPositiveRelation (![(1 : ℤ), -1]) :=
  ⟨fun _ ↦ 1, fun _ ↦ Nat.one_pos, by simp [Fin.sum_univ_two]⟩

/-- Negative witness showing `HasPositiveRelation` cannot be dropped for surjectivity of
`torusCoordHom`: `a : Fin 1 → ℤ := fun _ ↦ 1` generates `ℤ`, fails `HasPositiveRelation`, and
`AddMonoidAlgebra.single (-1 : ℤ) (1 : ℚ)` has no preimage under `torusCoordHom ℚ a`. -/
theorem not_hasPositiveRelation_and_not_surjective_torusCoordHom_finOne :
    let a : Fin 1 → ℤ := fun _ ↦ 1
    AddSubgroup.closure (Set.range a) = ⊤ ∧ ¬ HasPositiveRelation a ∧
      ¬ Function.Surjective (torusCoordHom ℚ a) := by
  intro a
  refine ⟨top_unique fun z _ ↦ by
      have h1 : (1 : ℤ) ∈ AddSubgroup.closure (Set.range a) :=
        AddSubgroup.subset_closure (Set.mem_range_self (0 : Fin 1))
      simpa using zsmul_mem h1 z,
    fun ⟨l, hlpos, hsum⟩ ↦ by
      simp only [Fin.sum_univ_one, a, nsmul_eq_mul, mul_one] at hsum; have := hlpos 0; omega,
    fun hsurj ↦ ?_⟩
  obtain ⟨f, hf⟩ := hsurj (AddMonoidAlgebra.single (-1 : ℤ) (1 : ℚ))
  let ev : AddMonoidAlgebra ℚ ℤ →+ ℚ :=
    (FunLike.evalAddMonoidHom (ℤ →₀ ℚ) (-1 : ℤ)).comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  have h1 : ev (torusCoordHom ℚ a f) = 1 := by
    rw [hf]; change (AddMonoidAlgebra.single (-1 : ℤ) (1 : ℚ)).coeff (-1 : ℤ) = 1
    rw [AddMonoidAlgebra.coeff_single]; simp
  have h0 : ev (torusCoordHom ℚ a f) = 0 := by
    rw [f.as_sum, map_sum, map_sum]; refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [torusCoordHom_monomial]; change (AddMonoidAlgebra.single _ _).coeff (-1 : ℤ) = 0
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finsupp.sum_fintype d (fun j k ↦ k • a j) (fun _ ↦ zero_nsmul _)]
    simp only [Fin.sum_univ_one, a, nsmul_eq_mul, mul_one]
    exact ite_eq_right_iff.2 fun h ↦ by omega
  linarith

/-- The projective-line fan `projectiveLineFan` is Fano. -/
theorem isFano_projectiveLineFan : projectiveLineFan.IsFano := by
  refine ⟨isRegular_projectiveLineFan, isComplete_projectiveLineFan, ?_⟩
  rw [isStrictlyUpperConvexOnMaximal_projectiveLineFan_iff, map_neg,
    projectiveLineFan.divisorOfSupportFunction_canonicalSupportFunction isRegular_projectiveLineFan,
    map_neg, projectiveLineDegreeHom_apply, Fan.canonicalDivisor_apply, Fan.canonicalDivisor_apply]
  norm_num

/-- The projective-line fan `projectiveLineFan` is weak Fano. -/
theorem isWeakFano_projectiveLineFan : projectiveLineFan.IsWeakFano :=
  isFano_projectiveLineFan.isWeakFano

/-- The pair of opposite rays `{ρ_+, ρ_-}` of `ℙ¹` is a primitive collection. -/
theorem isPrimitiveCollection_projectiveLineFan_pair :
    projectiveLineFan.IsPrimitiveCollection ({projectiveLinePosRay, projectiveLineNegRay} :
      Finset projectiveLineFan.Ray) := by
  refine ⟨?_, fun Q hQ ↦ ?_⟩
  · rintro ⟨σ, hσ, hle⟩
    have h1 : (1 : Fin 1 → ℝ) ∈ projectiveLinePosRay.toCone.val := by
      simpa [rayGenerator_projectiveLinePosRay, intCast_finOne_one] using
        projectiveLineFan.rayGenerator_mem projectiveLinePosRay
    have hm1 : (-1 : Fin 1 → ℝ) ∈ projectiveLineNegRay.toCone.val := by
      simpa [rayGenerator_projectiveLineNegRay, intCast_finOne_one] using
        projectiveLineFan.rayGenerator_mem projectiveLineNegRay
    rcases (mem_projectiveLineFan_cones σ).1 hσ with rfl | rfl | rfl
    · exact one_ne_zero (hle projectiveLinePosRay (by simp) h1)
    · have := (mem_affineRayCone_iff (-1)).1 (hle projectiveLineNegRay (by simp) hm1)
      norm_num at this
    · have := (mem_negativeRayCone_iff 1).1 (hle projectiveLinePosRay (by simp) h1)
      norm_num at this
  · have hcard : Q.card < 2 := by
      rw [← Finset.card_pair projectiveLinePosRay_ne_negRay]; exact Finset.card_lt_card hQ
    rcases le_iff_lt_or_eq.1 (Nat.lt_succ_iff.1 hcard) with h0 | h1
    · rw [Nat.lt_one_iff, Finset.card_eq_zero] at h0; subst h0
      exact ⟨⊥, (mem_projectiveLineFan_cones ⊥).2 (Or.inl rfl),
        fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    · obtain ⟨ρ, rfl⟩ := Finset.card_eq_one.1 h1
      exact ⟨ρ.toCone.val, ρ.toCone.property, fun _ hν ↦ (Finset.mem_singleton.1 hν) ▸ le_rfl⟩

/-- The singleton `{ρ_+}` of `ℙ¹` is not a primitive collection. -/
theorem not_isPrimitiveCollection_projectiveLineFan_singleton :
    ¬ projectiveLineFan.IsPrimitiveCollection ({projectiveLinePosRay} :
      Finset projectiveLineFan.Ray) := fun h ↦
  h.1 ⟨projectiveLinePosRay.toCone.val, projectiveLinePosRay.toCone.property,
    fun _ hν ↦ (Finset.mem_singleton.1 hν) ▸ le_rfl⟩

/-- The Stanley–Reisner ideal of `ℙ¹` is generated by `X ρ_+ * X ρ_-`. -/
theorem stanleyReisnerIdeal_projectiveLineFan (R : Type*) [CommSemiring R] :
    projectiveLineFan.stanleyReisnerIdeal R =
      Ideal.span {(MvPolynomial.X projectiveLinePosRay : MvPolynomial projectiveLineFan.Ray R) *
        MvPolynomial.X projectiveLineNegRay} := by
  classical
  have hset : {P : Finset projectiveLineFan.Ray | projectiveLineFan.IsPrimitiveCollection P} =
      {{projectiveLinePosRay, projectiveLineNegRay}} := by
    ext P; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hP ↦ ?_, fun h ↦ h ▸ isPrimitiveCollection_projectiveLineFan_pair⟩
    have _ : Nonempty projectiveLineFan.cones := isComplete_projectiveLineFan.nonempty_cones
    refine Finset.eq_of_subset_of_card_le (fun ρ _ ↦ ?_)
      (by rw [Finset.card_pair projectiveLinePosRay_ne_negRay]; exact hP.two_le_card)
    rcases eq_projectiveLinePosRay_or_negRay ρ with rfl | rfl <;> simp
  rw [Fan.stanleyReisnerIdeal_def, hset, Set.image_singleton,
    Finset.prod_pair projectiveLinePosRay_ne_negRay]

private lemma hull_pair_eq_range {V : Type*} [AddCommGroup V] [Module ℝ V] (x y : V) :
    PointedCone.hull ℝ ({x, y} : Set V) = PointedCone.hull ℝ (Set.range ![x, y]) := by
  congr 1; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  exact ⟨fun h ↦ h.elim (fun hz ↦ ⟨0, hz.symm⟩) (fun hz ↦ ⟨1, hz.symm⟩),
    fun ⟨k, hk⟩ ↦ by fin_cases k <;> simp [← hk]⟩

private lemma primGen_of_hull_pair {i : (Fin 2 → ℤ) →+ (Fin 2 → ℝ)} {Φ : Fan i}
    {u v : Fin 2 → ℤ} (hli : LinearIndependent ℝ ![i u, i v])
    (hσ : PointedCone.hull ℝ {i u, i v} ∈ Φ.cones) {k : Fin 2} (hp : IsPrimitive (![u, v] k)) :
    primitiveGenerator Φ.lattice (Φ.isToricCone hσ)
      ((toricRayEquivOfLinearIndependent ![i u, i v] hli (hull_pair_eq_range (i u) (i v))).symm k) =
      ![u, v] k := by
  let e := toricRayEquivOfLinearIndependent ![i u, i v] hli (hull_pair_eq_range (i u) (i v))
  have hmem : i (![u, v] k) ∈ (e.symm k).val.toSubmodule := by
    have hk : ![i u, i v] k = i (![u, v] k) := by fin_cases k <;> rfl
    rw [← hk]
    exact (apply_mem_iff_toricRayEquivOfLinearIndependent ![i u, i v] hli
      (hull_pair_eq_range (i u) (i v)) (e.symm k) k).2 (e.apply_symm_apply k).symm
  exact (isPrimitiveGenerator_iff.2 ⟨hmem, hp⟩).eq_primitiveGenerator Φ.lattice (Φ.isToricCone hσ)
    |>.symm

private lemma starSubdivision_pair_cones {i : (Fin 2 → ℤ) →+ (Fin 2 → ℝ)} {Φ : Fan i}
    (hcomp : Φ.IsComplete) (hΦ : Φ.IsRegular) {u v : Fin 2 → ℤ} (hu : IsPrimitive u)
    (hv : IsPrimitive v) (hli : LinearIndependent ℝ ![i u, i v])
    (hσ : PointedCone.hull ℝ {i u, i v} ∈ Φ.cones) :
    let Ψ := Φ.starSubdivisionAlong hΦ hσ
    Ψ.IsComplete ∧ Ψ.IsRegular ∧ PointedCone.hull ℝ {i u, i (u + v)} ∈ Ψ.cones ∧
      PointedCone.hull ℝ {i v, i (u + v)} ∈ Ψ.cones ∧ ∃ ρ : Ψ.Ray, Ψ.rayGenerator ρ = u + v := by
  classical
  let σ := PointedCone.hull ℝ {i u, i v}
  intro Ψ
  have hσ_ne : σ ≠ ⊥ := fun hbot ↦ by
    have hmem : i u ∈ σ := PointedCone.subset_hull (Set.mem_insert (i u) _)
    rw [hbot] at hmem; exact hli.ne_zero 0 hmem
  let e := toricRayEquivOfLinearIndependent ![i u, i v] hli (hull_pair_eq_range (i u) (i v))
  let r₀ : ToricRay σ := e.symm 0; let r₁ : ToricRay σ := e.symm 1
  have hgen₀ : primitiveGenerator Φ.lattice (Φ.isToricCone hσ) r₀ = u :=
    primGen_of_hull_pair hli hσ (k := 0) hu
  have hgen₁ : primitiveGenerator Φ.lattice (Φ.isToricCone hσ) r₁ = v :=
    primGen_of_hull_pair hli hσ (k := 1) hv
  have hr_cases : ∀ r : ToricRay σ, r = r₀ ∨ r = r₁ := fun r ↦ by
    generalize hk : e r = k
    fin_cases k
    · exact Or.inl (e.injective (by simp [r₀, hk]))
    · exact Or.inr (e.injective (by simp [r₁, hk]))
  have hA : ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ) (Φ.isToricCone hσ).fg = {r₀, r₁} := by
    ext r; simp only [ToricRay.mem_faceFinset, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun _ ↦ hr_cases r, fun _ ↦ r.val.isFaceOf.le⟩
  have hrne : r₀ ≠ r₁ := fun h ↦ by have := congrArg e h; simp [r₀, r₁] at this
  have hbar : Φ.barycenterVector hσ = u + v := by
    rw [Fan.barycenterVector_def, hA, Finset.sum_pair hrne, hgen₀, hgen₁]
  have hstar : ∀ rk ro : ToricRay σ, rk ≠ ro →
      PointedCone.hull ℝ {i (primitiveGenerator Φ.lattice (Φ.isToricCone hσ) rk), i (u + v)} ∈
        Ψ.cones := fun rk ro hne ↦ by
    refine (Φ.mem_starSubdivisionAlong_cones hΦ hσ).2 (Or.inr ⟨σ, hσ, le_rfl, ?_⟩)
    rw [Fan.mem_starSubdivision_cones]
    refine ⟨{none, some rk}, ⟨ro, by rw [hA]; rcases hr_cases ro with rfl | rfl <;> simp,
      by simp [hne.symm]⟩, ?_⟩
    rw [starSubdivisionCone_def]; congr 1
    ext x; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨k, rfl | rfl, rfl⟩, rfl⟩
      · right; simp [starSubdivisionGenerator_none, hA, Finset.sum_pair hrne, hgen₀, hgen₁]
      · left; simp [starSubdivisionGenerator_some]
    · rintro (rfl | rfl)
      · exact ⟨_, ⟨some rk, Or.inr rfl, rfl⟩, by simp [starSubdivisionGenerator_some]⟩
      · exact ⟨_, ⟨none, Or.inl rfl, rfl⟩, by
          simp [starSubdivisionGenerator_none, hA, Finset.sum_pair hrne, hgen₀, hgen₁]⟩
  exact ⟨(Φ.starSubdivisionAlong_isSubdivision hΦ hσ hσ_ne).isComplete_iff.2 hcomp,
    Φ.isRegular_starSubdivisionAlong hΦ hσ, by simpa only [hgen₀] using hstar r₀ r₁ hrne,
    by simpa only [hgen₁] using hstar r₁ r₀ hrne.symm,
    Φ.starSubdivisionAlongRay hΦ hσ hσ_ne, by rw [Φ.rayGenerator_starSubdivisionAlongRay, hbar]⟩

/-- Existence of a complete regular fan in `ℝ²` that is *not* weak Fano (and hence not Fano),
built by three iterated regular star subdivisions of `ℙ²` adding `(1, 1)`, `(1, 2)`, and `(2, 3)`.
-/
theorem exists_complete_regular_not_isWeakFano :
    ∃ Φ : Fan ((Int.castAddHom ℝ).compLeft (Fin 2)),
      Φ.IsComplete ∧ Φ.IsRegular ∧ ¬ Φ.IsWeakFano ∧ ¬ Φ.IsFano := by
  classical
  let i₂ : (Fin 2 → ℤ) →+ (Fin 2 → ℝ) := (Int.castAddHom ℝ).compLeft (Fin 2)
  let hi₂ : IsIntegralLattice i₂ := isIntegralLattice_intCast 2
  let b₂ : Module.Basis (Fin 2) ℤ (Fin 2 → ℤ) := Pi.basisFun ℤ (Fin 2)
  let Φ₀ : Fan i₂ := Fan.projectiveSpace b₂ hi₂
  let e₀ : Fin 2 → ℤ := b₂ 0; let e₁ : Fin 2 → ℤ := b₂ 1
  have hprim : ∀ u : Fin 2 → ℤ, (∃ c₀ c₁ : ℤ, c₀ * u 0 + c₁ * u 1 = 1) → IsPrimitive u :=
    fun u ⟨c₀, c₁, hc⟩ ↦ isPrimitive_def.2
      ⟨c₀ • b₂.coord 0 + c₁ • b₂.coord 1, by simpa [b₂, Module.Basis.coord_apply] using hc⟩
  have hli : ∀ u v : Fin 2 → ℤ, (u 0 : ℝ) * (v 1 : ℝ) - (u 1 : ℝ) * (v 0 : ℝ) ≠ 0 →
      LinearIndependent ℝ ![i₂ u, i₂ v] := fun u v hdet ↦ by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 : c 0 * (u 0 : ℝ) + c 1 * (v 0 : ℝ) = 0 := by
      simpa [Fin.sum_univ_two, i₂] using congrFun hc 0
    have h1 : c 0 * (u 1 : ℝ) + c 1 * (v 1 : ℝ) = 0 := by
      simpa [Fin.sum_univ_two, i₂] using congrFun hc 1
    have hc0 : c 0 = 0 := (mul_eq_zero.1 (by linear_combination (v 1 : ℝ) * h0 - (v 0 : ℝ) * h1 :
      c 0 * ((u 0 : ℝ) * (v 1 : ℝ) - (u 1 : ℝ) * (v 0 : ℝ)) = 0)).resolve_right hdet
    have hc1 : c 1 = 0 := (mul_eq_zero.1 (by linear_combination (u 0 : ℝ) * h1 - (u 1 : ℝ) * h0 :
      c 1 * ((u 0 : ℝ) * (v 1 : ℝ) - (u 1 : ℝ) * (v 0 : ℝ)) = 0)).resolve_right hdet
    intro j; fin_cases j <;> assumption
  have hσ₁ : PointedCone.hull ℝ {i₂ e₀, i₂ e₁} ∈ Φ₀.cones := by
    rw [Fan.mem_projectiveSpace_cones]
    refine ⟨{some 0, some 1}, fun h ↦ by
      have : (none : Option (Fin 2)) ∈ ({some 0, some 1} : Set (Option (Fin 2))) := h.symm ▸ trivial
      simp at this, by rw [projectiveSpaceCone_def]; congr 1; ext x; simp [e₀, e₁]⟩
  have hΦ₀_reg := Fan.isRegular_projectiveSpace b₂ hi₂
  have hstep1 := starSubdivision_pair_cones (Fan.isComplete_projectiveSpace b₂ hi₂) hΦ₀_reg
    (hprim e₀ ⟨1, 0, by simp [e₀, b₂]⟩) (hprim e₁ ⟨0, 1, by simp [e₁, b₂]⟩)
    (hli e₀ e₁ (by simp [e₀, e₁, b₂])) hσ₁
  let Φ₁ := Φ₀.starSubdivisionAlong hΦ₀_reg hσ₁
  let v₁ : Fin 2 → ℤ := e₀ + e₁
  let τ₀ : PointedCone ℝ (Fin 2 → ℝ) := PointedCone.hull ℝ {i₂ e₀, i₂ v₁}
  have hstep2 := starSubdivision_pair_cones hstep1.1 hstep1.2.1
    (hprim e₁ ⟨0, 1, by simp [e₁, b₂]⟩) (hprim v₁ ⟨1, 0, by simp [v₁, e₀, e₁, b₂]⟩)
    (hli e₁ v₁ (by simp [v₁, e₀, e₁, b₂])) hstep1.2.2.2.1
  let Φ₂ := Φ₁.starSubdivisionAlong hstep1.2.1 hstep1.2.2.2.1
  have hτ₀_not : ∀ w : Fin 2 → ℤ, w 0 < w 1 → i₂ w ∉ τ₀ := fun w hw hmem ↦ by
    let φ : Module.Dual ℝ (Fin 2 → ℝ) :=
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    have hdual : φ ∈ PointedCone.dual (Module.Dual.eval ℝ (Fin 2 → ℝ)) τ₀ := by
      rw [PointedCone.dual_hull]; rintro _ (rfl | rfl) <;> simp [φ, i₂, e₀, e₁, v₁, b₂]
    have hge := hdual hmem
    simp only [Module.Dual.eval_apply, LinearMap.sub_apply, LinearMap.proj_apply, sub_nonneg,
      φ, i₂, AddMonoidHom.compLeft_apply, Function.comp_apply, Int.coe_castAddHom] at hge
    have : w 1 ≤ w 0 := by exact_mod_cast hge
    omega
  have hτ₀_2 : τ₀ ∈ Φ₂.cones := (Φ₁.mem_starSubdivisionAlong_cones hstep1.2.1 hstep1.2.2.2.1).2
    (Or.inl ⟨hstep1.2.2.1, fun hle ↦ hτ₀_not e₁ (by simp [e₁, b₂])
      (hle (PointedCone.subset_hull (Set.mem_insert _ _)))⟩)
  let v₂ : Fin 2 → ℤ := e₁ + v₁
  have hstep3 := starSubdivision_pair_cones hstep2.1 hstep2.2.1
    (hprim v₁ ⟨1, 0, by simp [v₁, e₀, e₁, b₂]⟩) (hprim v₂ ⟨1, 0, by simp [v₂, v₁, e₀, e₁, b₂]⟩)
    (hli v₁ v₂ (by simp [v₂, v₁, e₀, e₁, b₂]; norm_num)) hstep2.2.2.2.1
  let Φ₃ := Φ₂.starSubdivisionAlong hstep2.2.1 hstep2.2.2.2.1
  have hτ₀_3 : τ₀ ∈ Φ₃.cones := (Φ₂.mem_starSubdivisionAlong_cones hstep2.2.1 hstep2.2.2.2.1).2
    (Or.inl ⟨hτ₀_2, fun hle ↦ hτ₀_not v₂ (by simp [v₂, v₁, e₀, e₁, b₂])
      (hle (PointedCone.subset_hull (Set.mem_insert_of_mem _ (Set.mem_singleton _))))⟩)
  obtain ⟨ρ₃, hρ₃⟩ := hstep3.2.2.2.2
  have hnot_wf : ¬ Φ₃.IsWeakFano := fun hwf ↦ by
    obtain ⟨m, hmeq, hmge⟩ := (Φ₃.isWeakFano_iff_exists_character.1 hwf).2.2 τ₀ hτ₀_3
    have hli_τ₀ := hli e₀ v₁ (by simp [v₁, e₀, e₁, b₂])
    have hm_pair : ∀ (k : Fin 2), IsPrimitive (![e₀, v₁] k) → m (![e₀, v₁] k) = -1 := fun k hp ↦ by
      have hgen := primGen_of_hull_pair (Φ := Φ₃) hli_τ₀ hτ₀_3 (k := k) hp
      rw [← Φ₃.rayGenerator_ofToricRay ⟨τ₀, hτ₀_3⟩] at hgen
      rw [← hgen]; exact hmeq _ (Fan.Ray.toCone_ofToricRay_le Φ₃ ⟨τ₀, hτ₀_3⟩ _)
    have hm_e₀ : m e₀ = -1 := hm_pair 0 (hprim e₀ ⟨1, 0, by simp [e₀, b₂]⟩)
    have hm_v₁ : m v₁ = -1 := hm_pair 1 (hprim v₁ ⟨1, 0, by simp [v₁, e₀, e₁, b₂]⟩)
    have hm_e₁ : m e₁ = 0 := by
      have : m (e₀ + e₁) = -1 := hm_v₁; rw [map_add, hm_e₀] at this; omega
    have hm_ρ₃ := hmge ρ₃; rw [hρ₃] at hm_ρ₃
    have hv₃ : v₁ + v₂ = (2 : ℤ) • e₀ + (3 : ℤ) • e₁ := by
      ext j; fin_cases j <;> simp [v₂, v₁, e₀, e₁, b₂]
    rw [hv₃, map_add, map_zsmul, map_zsmul, hm_e₀, hm_e₁] at hm_ρ₃; norm_num at hm_ρ₃
  exact ⟨Φ₃, hstep3.1, hstep3.2.1, hnot_wf, fun hf ↦ hnot_wf hf.isWeakFano⟩

end ConcreteWitnesses

end TauCeti.Toric
