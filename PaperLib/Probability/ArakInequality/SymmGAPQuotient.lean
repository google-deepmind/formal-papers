module

public import PaperLib.Probability.ArakInequality.Progressions
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Group.Torsion
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Quotient Lattices, Kernel Propagation, and Dilation Bounds for Symmetric GAPs

Foundational lattice-quotient and dilation results for symmetric generalized arithmetic
progressions (GAPs) in additive commutative groups and Euclidean spaces.

## Main declarations

* `ProbabilityTheory.SymmGAP.size_dilate_le_ceil_pow_mul`:
  sharp dilation size bound $\mathrm{size}(P^C) \le \lceil 2C \rceil^r \mathrm{size}(P)$ in any
  additive commutative group.
* `ProbabilityTheory.SymmGAP.toEuc`, `ProbabilityTheory.SymmGAP.toEuc_injective`:
  canonical embedding $\mathbb{Z}^r \hookrightarrow \mathbb{R}^r$ and injectivity.
* `ProbabilityTheory.SymmGAP.mem_ker_of_toEuc_mem_span_real`:
  rational-to-real kernel propagation for homomorphisms $\Phi \colon \mathbb{Z}^r \to E$ into a
  torsion-free additive commutative group $E$.
* `ProbabilityTheory.SymmGAP.orthoSubspace`, `ProbabilityTheory.SymmGAP.orthoBasisPerp`,
  `ProbabilityTheory.SymmGAP.orthoProj`, `ProbabilityTheory.SymmGAP.orthoProjSection`,
  `ProbabilityTheory.SymmGAP.orthoProjLattice`,
  `ProbabilityTheory.SymmGAP.discreteTopology_orthoProjLattice`,
  `ProbabilityTheory.SymmGAP.isZLattice_orthoProjLattice`,
  `ProbabilityTheory.SymmGAP.exists_lift_orthoProj_le`:
  orthogonal quotient projection $\pi \colon \mathbb{R}^r \to \mathbb{R}^{r - d}$, discrete
  quotient $\mathbb{Z}$-lattice $\pi(\mathrm{span}_{\mathbb{Z}}(\{e_1,\dots,e_r\}))$, and
  bounded integer lifting.

## References

* Friedrich Götze, Andrei Yu. Zaitsev, *Improved applications of Arak's inequalities to the
  Littlewood--Offord problem*, arXiv:2304.02268 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Function Real Set
open scoped BigOperators Pointwise RealInnerProductSpace Topology

namespace ProbabilityTheory

namespace SymmGAP

/-! ### 1. Dilation Size Bound in Any Additive Commutative Group -/

section DilateBound

/-- In any additive commutative group $E$, the $C$-dilate of a rank-$r$ symmetric GAP $P$
satisfies $\mathrm{size}(P^C) \le \lceil 2 C \rceil^r \, \mathrm{size}(P)$ for all $C > 0$. -/
theorem size_dilate_le_ceil_pow_mul {E : Type*} [AddCommGroup E] {r : ℕ}
    (P : SymmGAP E r) {C : ℝ} (hC : 0 < C) :
    (P.dilate hC).size ≤ (Nat.ceil (2 * C)) ^ r * P.size := by
  classical
  set a : ℕ := Nat.ceil (2 * C)
  have ha_pos : 0 < a := Nat.ceil_pos.mpr (by linarith)
  have ha_ge : 2 * C ≤ (a : ℝ) := Nat.le_ceil (2 * C)
  have : NeZero a := ⟨Nat.ne_of_gt ha_pos⟩
  let S : Finset E := (P.dilate hC).finite_image.toFinset
  have hS_card : S.card = (P.dilate hC).size := by
    rw [size_def, Set.ncard_eq_toFinset_card _ (P.dilate hC).finite_image]
  let Pfin : Finset E := P.finite_image.toFinset
  have hP_card : Pfin.card = P.size := by
    rw [size_def, Set.ncard_eq_toFinset_card _ P.finite_image]
  let x : E → (Fin r → ℤ) := fun y ↦
    if hy : y ∈ (P.dilate hC).image then Classical.choose hy else 0
  have hx_spec : ∀ {y : E}, y ∈ (P.dilate hC).image →
      x y ∈ (P.dilate hC).box ∧ P.eval (x y) = y := by
    intro y hy
    have hch := Classical.choose_spec hy
    dsimp only [x]
    split_ifs
    exact ⟨hch.1, by simpa [eval_apply, gen_dilate] using hch.2⟩
  let φ : E → (Fin r → ZMod a) := fun y j ↦ (x y j : ZMod a)
  let T : Finset (Fin r → ZMod a) := Finset.univ
  have hfib : S.card = ∑ q ∈ T, (S.filter fun y ↦ φ y = q).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  have hfiber_le : ∀ q ∈ T, (S.filter fun y ↦ φ y = q).card ≤ P.size := by
    intro q _
    by_cases hemp : (S.filter fun y ↦ φ y = q) = ∅
    · simp [hemp]
    · obtain ⟨y₀, hy₀⟩ := Finset.ne_empty_iff_nonempty.mp hemp
      rw [Finset.mem_filter] at hy₀
      have hy₀_img : y₀ ∈ (P.dilate hC).image :=
        (P.dilate hC).finite_image.mem_toFinset.mp hy₀.1
      have hφ₀ : φ y₀ = q := hy₀.2
      obtain ⟨hx₀_box, hx₀_eval⟩ := hx_spec hy₀_img
      let z : E → (Fin r → ℤ) := fun y j ↦ (x y j - x y₀ j) / (a : ℤ)
      have hz_mul : ∀ {y : E}, y ∈ (S.filter fun y ↦ φ y = q) →
          ∀ j : Fin r, x y j - x y₀ j = (a : ℤ) * z y j := by
        intro y hy j
        rw [Finset.mem_filter] at hy
        have hφj : (x y j : ZMod a) = (x y₀ j : ZMod a) := congrFun (hy.2.trans hφ₀.symm) j
        have hdvd : (a : ℤ) ∣ x y j - x y₀ j := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
          exact hφj
        exact (Int.mul_ediv_cancel' hdvd).symm
      have hz_box : ∀ {y : E}, y ∈ (S.filter fun y ↦ φ y = q) → z y ∈ P.box := by
        intro y hy j
        have hy_img : y ∈ (P.dilate hC).image :=
          (P.dilate hC).finite_image.mem_toFinset.mp (Finset.mem_filter.mp hy).1
        obtain ⟨hx_box, _⟩ := hx_spec hy_img
        obtain ⟨hx_lo, hx_hi⟩ := hx_box j
        obtain ⟨hx₀_lo, hx₀_hi⟩ := hx₀_box j
        rw [dims_dilate] at hx_lo hx_hi hx₀_lo hx₀_hi
        have hmul : (x y j : ℝ) - (x y₀ j : ℝ) = (a : ℝ) * (z y j : ℝ) := by
          exact_mod_cast hz_mul hy j
        have ha_real : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
        have hLj : 0 < P.dims j := P.dims_pos j
        have hbound_lo : (a : ℝ) * -(P.dims j) ≤ (a : ℝ) * (z y j : ℝ) := by nlinarith
        have hbound_hi : (a : ℝ) * (z y j : ℝ) ≤ (a : ℝ) * P.dims j := by nlinarith
        exact ⟨le_of_mul_le_mul_left hbound_lo ha_real,
          le_of_mul_le_mul_left hbound_hi ha_real⟩
      have hz_rec : ∀ {y : E}, y ∈ (S.filter fun y ↦ φ y = q) →
          y = y₀ + (a : ℤ) • P.eval (z y) := by
        intro y hy
        have hy_img : y ∈ (P.dilate hC).image :=
          (P.dilate hC).finite_image.mem_toFinset.mp (Finset.mem_filter.mp hy).1
        obtain ⟨_, hx_eval⟩ := hx_spec hy_img
        have hx_eq : x y = x y₀ + (a : ℤ) • z y := by
          ext j
          have h := hz_mul hy j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith
        calc y = P.eval (x y) := hx_eval.symm
          _ = P.eval (x y₀ + (a : ℤ) • z y) := by rw [hx_eq]
          _ = P.eval (x y₀) + (a : ℤ) • P.eval (z y) := by rw [map_add, map_zsmul]
          _ = y₀ + (a : ℤ) • P.eval (z y) := by rw [hx₀_eval]
      rw [← hP_card]
      refine Finset.card_le_card_of_injOn (fun y ↦ P.eval (z y)) ?_ ?_
      · intro y hy
        exact P.finite_image.mem_toFinset.mpr ⟨z y, hz_box hy, rfl⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        dsimp only at heq
        rw [hz_rec hy₁, hz_rec hy₂, heq]
  rw [← hS_card, hfib]
  calc ∑ q ∈ T, (S.filter fun y ↦ φ y = q).card
      ≤ ∑ _q ∈ T, P.size := Finset.sum_le_sum hfiber_le
    _ = T.card * P.size := by simp
    _ = a ^ r * P.size := by
        simp [T, ZMod.card, Fintype.card_fin]

end DilateBound

/-! ### 2. Integer-Lattice Embedding and Standard Euclidean Lattice -/

section StandardLattice

/-- Canonical embedding $\mathbb{Z}^r \hookrightarrow \mathbb{R}^r$ as an additive group
homomorphism into `EuclideanSpace ℝ (Fin r)`. -/
def toEuc (r : ℕ) : (Fin r → ℤ) →+ EuclideanSpace ℝ (Fin r) where
  toFun z := WithLp.toLp 2 fun j ↦ (z j : ℝ)
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp

/-- Definitional unfolding of `SymmGAP.toEuc`. -/
theorem toEuc_def (r : ℕ) (z : Fin r → ℤ) :
    SymmGAP.toEuc r z = WithLp.toLp 2 fun j ↦ (z j : ℝ) := by
  unfold SymmGAP.toEuc; rfl

/-- Coordinatewise evaluation of `SymmGAP.toEuc`. -/
@[simp]
theorem toEuc_apply (r : ℕ) (z : Fin r → ℤ) (j : Fin r) :
    SymmGAP.toEuc r z j = (z j : ℝ) := by
  unfold SymmGAP.toEuc; rfl

/-- `SymmGAP.toEuc r` is injective. -/
theorem toEuc_injective (r : ℕ) : Function.Injective (SymmGAP.toEuc r) := by
  intro x y heq
  ext j
  have hj := congrArg (fun u : EuclideanSpace ℝ (Fin r) ↦ u j) heq
  simp only [toEuc_apply] at hj
  exact Int.cast_injective hj

/-- Equality of `SymmGAP.toEuc r` values holds if and only if the integer tuples agree. -/
@[simp]
theorem toEuc_inj (r : ℕ) {x y : Fin r → ℤ} :
    SymmGAP.toEuc r x = SymmGAP.toEuc r y ↔ x = y :=
  (toEuc_injective r).eq_iff

private lemma mem_span_basisFun_iff_exists_toEuc (r : ℕ) (x : EuclideanSpace ℝ (Fin r)) :
    x ∈ Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin r) ℝ)) ↔
      ∃ z : Fin r → ℤ, SymmGAP.toEuc r z = x := by
  let b := (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
  rw [← OrthonormalBasis.coe_toBasis, b.mem_span_iff_repr_mem ℤ x]
  constructor
  · intro hx
    choose z hz using hx
    refine ⟨z, ?_⟩
    ext j
    have hrepr : b.repr x j = x j := by simp [b, EuclideanSpace.basisFun_toBasis]
    simpa [toEuc_apply, hrepr] using hz j
  · rintro ⟨z, rfl⟩ i
    refine ⟨z i, ?_⟩
    simp [b, toEuc_apply, EuclideanSpace.basisFun_toBasis]

end StandardLattice

/-! ### 3. Rational-to-Real Kernel Propagation -/

section KernelPropagation

private def toRat (r : ℕ) : (Fin r → ℤ) →+ (Fin r → ℚ) where
  toFun z i := (z i : ℚ)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

private lemma toRat_apply (r : ℕ) (z : Fin r → ℤ) (i : Fin r) :
    toRat r z i = (z i : ℚ) := rfl

private lemma toRat_mem_span_of_toEuc_mem_span_real {r d : ℕ} {v : Fin d → (Fin r → ℤ)}
    {z : Fin r → ℤ}
    (hz : SymmGAP.toEuc r z ∈ Submodule.span ℝ (Set.range (fun j ↦ SymmGAP.toEuc r (v j)))) :
    toRat r z ∈ Submodule.span ℚ (Set.range (fun j ↦ toRat r (v j))) := by
  classical
  let WQ : Submodule ℚ (Fin r → ℚ) := Submodule.span ℚ (Set.range (fun j ↦ toRat r (v j)))
  by_contra hz_not
  have hmk_ne : WQ.mkQ (toRat r z) ≠ 0 := by
    rwa [ne_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero ℚ hmk_ne
  let f : Module.Dual ℚ (Fin r → ℚ) := g.comp WQ.mkQ
  have hf_v : ∀ j : Fin d, f (toRat r (v j)) = 0 := fun j ↦ by
    have hmem : toRat r (v j) ∈ WQ := Submodule.subset_span ⟨j, rfl⟩
    simp [f, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero WQ).mpr hmem]
  have hf_z : f (toRat r z) ≠ 0 := by simpa [f] using hg
  let fR : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ i : Fin r, ((f (Pi.single i 1) : ℚ) : ℝ) * x i
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring }
  have hfR_int : ∀ w : Fin r → ℤ, fR (SymmGAP.toEuc r w) = (f (toRat r w) : ℝ) := fun w ↦ by
    have hdecomp : toRat r w = ∑ i : Fin r, (w i : ℚ) • Pi.single i (1 : ℚ) := by
      ext i
      simp [toRat_apply, Pi.single_apply]
    have hf_eq : f (toRat r w) = ∑ i : Fin r, (w i : ℚ) * f (Pi.single i 1) := by
      rw [hdecomp, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    simp only [fR, LinearMap.coe_mk, AddHom.coe_mk, toEuc_apply, hf_eq, Rat.cast_sum,
      Rat.cast_mul, Rat.cast_intCast]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hker : Submodule.span ℝ (Set.range (fun j ↦ SymmGAP.toEuc r (v j))) ≤
      LinearMap.ker fR := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hfR_int (v j), hf_v j, Rat.cast_zero]
  have hfR_z : fR (SymmGAP.toEuc r z) = 0 := LinearMap.mem_ker.mp (hker hz)
  rw [hfR_int z, Rat.cast_eq_zero] at hfR_z
  exact hf_z hfR_z

/-- If $\Phi \colon \mathbb{Z}^r \to E$ into a torsion-free additive commutative group vanishes on
$v_1, \dots, v_d \in \mathbb{Z}^r$, then $\Phi(z) = 0$ for every $z \in \mathbb{Z}^r$ whose
Euclidean image lies in $\mathrm{span}_{\mathbb{R}}(\{v_1, \dots, v_d\})$. -/
theorem mem_ker_of_toEuc_mem_span_real {E : Type*} [AddCommGroup E] [IsAddTorsionFree E]
    {r d : ℕ} {v : Fin d → (Fin r → ℤ)} (Φ : (Fin r → ℤ) →+ E)
    (hv : ∀ j, Φ (v j) = 0) {z : Fin r → ℤ}
    (hz : SymmGAP.toEuc r z ∈ Submodule.span ℝ (Set.range (fun j ↦ SymmGAP.toEuc r (v j)))) :
    Φ z = 0 := by
  classical
  have hzQ : toRat r z ∈ Submodule.span ℚ (Set.range (fun j ↦ toRat r (v j))) :=
    toRat_mem_span_of_toEuc_mem_span_real hz
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hzQ
  let m : ℕ := ∏ j : Fin d, (q j).den
  have hm_pos : 0 < m := Finset.prod_pos fun j _ ↦ (q j).pos
  let a : Fin d → ℤ := fun j ↦
    (q j).num * ∏ k ∈ Finset.univ.erase j, ((q k).den : ℤ)
  have ha_eq : ∀ j : Fin d, (a j : ℚ) = (m : ℚ) * q j := fun j ↦ by
    have hmul : (q j).num = q j * ((q j).den : ℚ) := by
      have := (q j).mul_den_eq_num
      linarith
    have hprod : (∏ k ∈ Finset.univ.erase j, ((q k).den : ℚ)) * ((q j).den : ℚ) = (m : ℚ) := by
      have h' := Finset.mul_prod_erase Finset.univ (fun k : Fin d ↦ ((q k).den : ℚ))
        (Finset.mem_univ j)
      simpa [m, mul_comm] using h'
    calc (a j : ℚ)
        = ((q j).num : ℚ) * ∏ k ∈ Finset.univ.erase j, ((q k).den : ℚ) := by
            simp [a]
      _ = (q j * ((q j).den : ℚ)) * ∏ k ∈ Finset.univ.erase j, ((q k).den : ℚ) := by
            rw [hmul]
      _ = ((∏ k ∈ Finset.univ.erase j, ((q k).den : ℚ)) * ((q j).den : ℚ)) * q j := by ring
      _ = (m : ℚ) * q j := by rw [hprod]
  have hz_int : (m : ℤ) • z = ∑ j : Fin d, a j • v j := by
    ext i
    have hqi := congrFun hq i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toRat_apply] at hqi
    have hq_mul : (m : ℚ) * (z i : ℚ) = ∑ j : Fin d, (a j : ℚ) * (v j i : ℚ) := by
      calc (m : ℚ) * (z i : ℚ)
          = (m : ℚ) * ∑ j : Fin d, q j * (v j i : ℚ) := by rw [hqi]
        _ = ∑ j : Fin d, ((m : ℚ) * q j) * (v j i : ℚ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
        _ = ∑ j : Fin d, (a j : ℚ) * (v j i : ℚ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [ha_eq j]
    have hcast : (((m : ℤ) • z) i : ℚ) = ((∑ j : Fin d, a j • v j) i : ℚ) := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hq_mul
    exact Int.cast_injective hcast
  have hΦ : m • Φ z = m • (0 : E) := by
    have hnat : (m : ℤ) • Φ z = 0 := by
      calc (m : ℤ) • Φ z = Φ ((m : ℤ) • z) := (map_zsmul Φ (m : ℤ) z).symm
        _ = Φ (∑ j : Fin d, a j • v j) := by rw [hz_int]
        _ = ∑ j : Fin d, Φ (a j • v j) := map_sum Φ _ _
        _ = ∑ j : Fin d, a j • Φ (v j) := by
            refine Finset.sum_congr rfl fun j _ ↦ map_zsmul Φ (a j) (v j)
        _ = 0 := by simp [hv]
    simpa [natCast_zsmul, smul_zero] using hnat
  exact eq_of_nsmul_eq_nsmul_of_addCommute hm_pos.ne' (AddCommute.all _ _) hΦ

end KernelPropagation

/-! ### 4. Orthogonal Quotient Projection and Quotient Lattice API -/

section OrthogonalQuotient

/-- Real subspace spanned by the Euclidean images of integer vectors $v_1, \dots, v_d$. -/
def orthoSubspace {r d : ℕ} (v : Fin d → (Fin r → ℤ)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin r)) :=
  Submodule.span ℝ (Set.range (fun j ↦ SymmGAP.toEuc r (v j)))

/-- Definitional unfolding of `SymmGAP.orthoSubspace`. -/
theorem orthoSubspace_def {r d : ℕ} (v : Fin d → (Fin r → ℤ)) :
    SymmGAP.orthoSubspace v =
      Submodule.span ℝ (Set.range (fun j ↦ SymmGAP.toEuc r (v j))) := by
  unfold SymmGAP.orthoSubspace; rfl

/-- Dimension of the orthogonal complement `(SymmGAP.orthoSubspace v)ᗮ`. -/
theorem finrank_orthoSubspace_perp {r d : ℕ} {v : Fin d → (Fin r → ℤ)}
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j))) :
    Module.finrank ℝ (SymmGAP.orthoSubspace v)ᗮ = r - d := by
  have hspan : Module.finrank ℝ (SymmGAP.orthoSubspace v) = d := by
    rw [orthoSubspace_def, finrank_span_eq_card hli, Fintype.card_fin]
  have hadd := Submodule.finrank_add_finrank_orthogonal (SymmGAP.orthoSubspace v)
  rw [hspan, finrank_euclideanSpace_fin] at hadd
  omega

/-- Orthonormal basis of `(SymmGAP.orthoSubspace v)ᗮ` indexed by `Fin (r - d)`. -/
def orthoBasisPerp {r d : ℕ} {v : Fin d → (Fin r → ℤ)}
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j))) :
    OrthonormalBasis (Fin (r - d)) ℝ (SymmGAP.orthoSubspace v)ᗮ :=
  (stdOrthonormalBasis ℝ (SymmGAP.orthoSubspace v)ᗮ).reindex
    (finCongr (finrank_orthoSubspace_perp hli))

/-- Orthogonal quotient projection $\pi \colon \mathbb{R}^r \to \mathbb{R}^{r - d}$ along
`SymmGAP.orthoSubspace v`. -/
def orthoProj {r d : ℕ} {v : Fin d → (Fin r → ℤ)}
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j))) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r - d)) :=
  (SymmGAP.orthoBasisPerp hli).repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.codRestrict (SymmGAP.orthoSubspace v)ᗮ.starProjection
      (SymmGAP.orthoSubspace v)ᗮ
      (fun x ↦ (SymmGAP.orthoSubspace v)ᗮ.starProjection_apply_mem x))

/-- Definitional unfolding of `SymmGAP.orthoProj`. -/
theorem orthoProj_def {r d : ℕ} {v : Fin d → (Fin r → ℤ)}
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j))) :
    SymmGAP.orthoProj hli =
      (SymmGAP.orthoBasisPerp hli).repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.codRestrict (SymmGAP.orthoSubspace v)ᗮ.starProjection
          (SymmGAP.orthoSubspace v)ᗮ
          (fun x ↦ (SymmGAP.orthoSubspace v)ᗮ.starProjection_apply_mem x)) := by
  unfold SymmGAP.orthoProj; rfl

/-- Explicit isometric right-inverse section $\mathbb{R}^{r - d} \to \mathbb{R}^r$ of
`SymmGAP.orthoProj hli`. -/
def orthoProjSection {r d : ℕ} {v : Fin d → (Fin r → ℤ)}
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j))) :
    EuclideanSpace ℝ (Fin (r - d)) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  (SymmGAP.orthoSubspace v)ᗮ.subtypeL.comp
    (SymmGAP.orthoBasisPerp hli).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- `SymmGAP.orthoProjSection hli` is a right inverse of `SymmGAP.orthoProj hli`. -/
theorem orthoProj_orthoProjSection {r d : ℕ} {v : Fin d → (Fin r → ℤ)}
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j)))
    (y : EuclideanSpace ℝ (Fin (r - d))) :
    SymmGAP.orthoProj hli (SymmGAP.orthoProjSection hli y) = y := by
  dsimp only [orthoProj, orthoProjSection, ContinuousLinearMap.comp_apply,
    Submodule.coe_subtypeL, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe]
  have hmem :
      (ContinuousLinearMap.codRestrict (SymmGAP.orthoSubspace v)ᗮ.starProjection
        (SymmGAP.orthoSubspace v)ᗮ
        (fun x ↦ (SymmGAP.orthoSubspace v)ᗮ.starProjection_apply_mem x))
        ((SymmGAP.orthoSubspace v)ᗮ.subtype ((SymmGAP.orthoBasisPerp hli).repr.symm y)) =
        (SymmGAP.orthoBasisPerp hli).repr.symm y := by
    ext1
    rw [ContinuousLinearMap.coe_codRestrict_apply, Submodule.coe_subtype]
    exact (SymmGAP.orthoSubspace v)ᗮ.starProjection_mem_subspace_eq_self _
  rw [hmem]
  exact (SymmGAP.orthoBasisPerp hli).repr.apply_symm_apply y

private lemma norm_orthoProjSection {r d : ℕ} {v : Fin d → (Fin r → ℤ)}
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j)))
    (y : EuclideanSpace ℝ (Fin (r - d))) :
    ‖SymmGAP.orthoProjSection hli y‖ = ‖y‖ := by
  dsimp only [orthoProjSection, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]
  rw [Submodule.coe_subtype, Submodule.norm_coe, LinearIsometryEquiv.norm_map]

private lemma norm_perpProj_eq_norm_orthoProj {r d : ℕ} {v : Fin d → (Fin r → ℤ)}
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j)))
    (x : EuclideanSpace ℝ (Fin r)) :
    ‖(SymmGAP.orthoSubspace v)ᗮ.starProjection x‖ = ‖SymmGAP.orthoProj hli x‖ := by
  dsimp only [orthoProj, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]
  rw [(SymmGAP.orthoBasisPerp hli).repr.norm_map, ← Submodule.norm_coe,
    ContinuousLinearMap.coe_codRestrict_apply]

/-- The kernel of `SymmGAP.orthoProj hli` equals `SymmGAP.orthoSubspace v`. -/
theorem ker_orthoProj {r d : ℕ} {v : Fin d → (Fin r → ℤ)}
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j))) :
    LinearMap.ker (SymmGAP.orthoProj hli).toLinearMap = SymmGAP.orthoSubspace v := by
  ext x
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, orthoProj_def]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.map_eq_zero_iff]
  rw [← Subtype.coe_inj, Submodule.coe_zero, ContinuousLinearMap.coe_codRestrict_apply,
    Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]

/-- `SymmGAP.orthoProj hli` is surjective. -/
theorem surjective_orthoProj {r d : ℕ} {v : Fin d → (Fin r → ℤ)}
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j))) :
    Function.Surjective (SymmGAP.orthoProj hli) :=
  fun y ↦ ⟨SymmGAP.orthoProjSection hli y, orthoProj_orthoProjSection hli y⟩

/-- The image of a compact set under `SymmGAP.orthoProj hli` is compact. -/
theorem isCompact_image_orthoProj {r d : ℕ} {v : Fin d → (Fin r → ℤ)}
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j)))
    {K : Set (EuclideanSpace ℝ (Fin r))} (hK : IsCompact K) :
    IsCompact (SymmGAP.orthoProj hli '' K) :=
  hK.image (SymmGAP.orthoProj hli).continuous

/-- The image of a convex set under `SymmGAP.orthoProj hli` is convex. -/
theorem convex_image_orthoProj {r d : ℕ} {v : Fin d → (Fin r → ℤ)}
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j)))
    {K : Set (EuclideanSpace ℝ (Fin r))} (hK : Convex ℝ K) :
    Convex ℝ (SymmGAP.orthoProj hli '' K) :=
  hK.linear_image (SymmGAP.orthoProj hli).toLinearMap

/-- Symmetry under negation is preserved by `SymmGAP.orthoProj hli`. -/
theorem neg_mem_image_orthoProj {r d : ℕ} {v : Fin d → (Fin r → ℤ)}
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j)))
    {K : Set (EuclideanSpace ℝ (Fin r))} (hK : ∀ x ∈ K, -x ∈ K) :
    ∀ y ∈ SymmGAP.orthoProj hli '' K, -y ∈ SymmGAP.orthoProj hli '' K := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨-x, hK x hx, map_neg (SymmGAP.orthoProj hli) x⟩

/-- Nonemptiness of the interior is preserved by `SymmGAP.orthoProj hli`. -/
theorem interior_image_orthoProj_nonempty {r d : ℕ} {v : Fin d → (Fin r → ℤ)}
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j)))
    {K : Set (EuclideanSpace ℝ (Fin r))} (hK : (interior K).Nonempty) :
    (interior (SymmGAP.orthoProj hli '' K)).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hK
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hball_K : Metric.ball x₀ ε ⊆ K := hball.trans interior_subset
  refine ⟨SymmGAP.orthoProj hli x₀, mem_interior.mpr
    ⟨Metric.ball (SymmGAP.orthoProj hli x₀) ε, ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hε_pos⟩⟩
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  let x : EuclideanSpace ℝ (Fin r) :=
    x₀ + SymmGAP.orthoProjSection hli (y - SymmGAP.orthoProj hli x₀)
  refine ⟨x, hball_K ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_orthoProjSection]
    exact hy
  · simp [x, map_add, orthoProj_orthoProjSection]

/-- The quotient lattice $\pi(\mathbb{Z}^r) \le \mathbb{R}^{r - d}$. -/
def orthoProjLattice {r d : ℕ} {v : Fin d → (Fin r → ℤ)}
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j))) :
    Submodule ℤ (EuclideanSpace ℝ (Fin (r - d))) :=
  Submodule.map ((SymmGAP.orthoProj hli).toLinearMap.restrictScalars ℤ)
    (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin r) ℝ)))

/-- Definitional unfolding of `SymmGAP.orthoProjLattice`. -/
theorem orthoProjLattice_def {r d : ℕ} {v : Fin d → (Fin r → ℤ)}
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j))) :
    SymmGAP.orthoProjLattice hli =
      Submodule.map ((SymmGAP.orthoProj hli).toLinearMap.restrictScalars ℤ)
        (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin r) ℝ))) := by
  unfold SymmGAP.orthoProjLattice; rfl

/-- Membership in `SymmGAP.orthoProjLattice hli` is equivalent to being the `orthoProj hli` image
of an integer vector. -/
theorem mem_orthoProjLattice_iff {r d : ℕ} {v : Fin d → (Fin r → ℤ)}
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j)))
    (u : EuclideanSpace ℝ (Fin (r - d))) :
    u ∈ SymmGAP.orthoProjLattice hli ↔
      ∃ z : Fin r → ℤ, SymmGAP.orthoProj hli (SymmGAP.toEuc r z) = u := by
  rw [orthoProjLattice_def, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, rfl⟩ := (mem_span_basisFun_iff_exists_toEuc r x).mp hx
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨SymmGAP.toEuc r z,
      (mem_span_basisFun_iff_exists_toEuc r _).mpr ⟨z, rfl⟩, rfl⟩

private lemma orthoProj_toEuc_sub_sum_smul {r d : ℕ} {v : Fin d → (Fin r → ℤ)}
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j)))
    (z : Fin r → ℤ) (k : Fin d → ℤ) :
    SymmGAP.orthoProj hli (SymmGAP.toEuc r (z - ∑ j : Fin d, k j • v j)) =
      SymmGAP.orthoProj hli (SymmGAP.toEuc r z) := by
  have hv_ker : ∀ j : Fin d, SymmGAP.orthoProj hli (SymmGAP.toEuc r (v j)) = 0 := fun j ↦ by
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.mem_ker, ker_orthoProj hli, orthoSubspace_def]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hzero : ∑ j : Fin d, SymmGAP.orthoProj hli (SymmGAP.toEuc r (k j • v j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_zsmul, map_zsmul, hv_ker j, smul_zero]
  rw [map_sub, map_sub, map_sum, map_sum, hzero, sub_zero]

/-- The quotient lattice `SymmGAP.orthoProjLattice hli` is discrete. -/
@[instance]
theorem discreteTopology_orthoProjLattice {r d : ℕ} {v : Fin d → (Fin r → ℤ)}
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j))) :
    DiscreteTopology (SymmGAP.orthoProjLattice hli) := by
  classical
  let R : ℝ := 1 + (1 / 2 : ℝ) * ∑ j : Fin d, ‖SymmGAP.toEuc r (v j)‖
  let b := (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
  have hlat_fin :
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) R ∩
        (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin r) ℝ)) :
          Set (EuclideanSpace ℝ (Fin r)))).Finite := by
    rw [← OrthonormalBasis.coe_toBasis]
    exact ZSpan.setFinite_inter b Metric.isBounded_closedBall
  let Bq : Set (EuclideanSpace ℝ (Fin (r - d))) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin (r - d))) 1 ∩
      (SymmGAP.orthoProjLattice hli : Set (EuclideanSpace ℝ (Fin (r - d))))
  have hBq_sub : Bq ⊆ SymmGAP.orthoProj hli ''
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) R ∩
        (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin r) ℝ)) :
          Set (EuclideanSpace ℝ (Fin r)))) := by
    rintro u ⟨hu_ball, hu_lat⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hu_ball
    rw [SetLike.mem_coe, mem_orthoProjLattice_iff] at hu_lat
    obtain ⟨z, rfl⟩ := hu_lat
    let V := SymmGAP.orthoSubspace v
    let x := SymmGAP.toEuc r z
    have hx_split : V.starProjection x + Vᗮ.starProjection x = x :=
      V.starProjection_add_starProjection_orthogonal x
    let bv : Module.Basis (Fin d) ℝ V := Module.Basis.span hli
    let c : Fin d → ℝ := fun j ↦ bv.repr ⟨V.starProjection x, V.starProjection_apply_mem x⟩ j
    have hV_sum : V.starProjection x = ∑ j : Fin d, c j • SymmGAP.toEuc r (v j) := by
      have hrepr : ∑ j : Fin d, c j • bv j =
          ⟨V.starProjection x, V.starProjection_apply_mem x⟩ := bv.sum_repr _
      have hcoe := congrArg V.subtype hrepr
      rw [map_sum] at hcoe
      refine hcoe.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [map_smul, Submodule.coe_subtype]
      congr 1
      exact Module.Basis.coe_span_apply hli j
    let k : Fin d → ℤ := fun j ↦ round (c j)
    let z' : Fin r → ℤ := z - ∑ j : Fin d, k j • v j
    have hproj_eq : SymmGAP.orthoProj hli (SymmGAP.toEuc r z') =
        SymmGAP.orthoProj hli (SymmGAP.toEuc r z) :=
      orthoProj_toEuc_sub_sum_smul hli z k
    refine ⟨SymmGAP.toEuc r z',
      ⟨?_, (mem_span_basisFun_iff_exists_toEuc r _).mpr ⟨z', rfl⟩⟩, hproj_eq⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx'_eq : SymmGAP.toEuc r z' =
        Vᗮ.starProjection x + ∑ j : Fin d, (c j - (k j : ℝ)) • SymmGAP.toEuc r (v j) := by
      have hz'_sub : SymmGAP.toEuc r z' =
          x - ∑ j : Fin d, (k j : ℝ) • SymmGAP.toEuc r (v j) := by
        dsimp only [z', x]
        rw [map_sub, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
      calc SymmGAP.toEuc r z'
          = x - ∑ j : Fin d, (k j : ℝ) • SymmGAP.toEuc r (v j) := hz'_sub
        _ = (V.starProjection x + Vᗮ.starProjection x) -
              ∑ j : Fin d, (k j : ℝ) • SymmGAP.toEuc r (v j) := by rw [hx_split]
        _ = Vᗮ.starProjection x + (∑ j : Fin d, c j • SymmGAP.toEuc r (v j) -
              ∑ j : Fin d, (k j : ℝ) • SymmGAP.toEuc r (v j)) := by rw [hV_sum]; abel
        _ = Vᗮ.starProjection x + ∑ j : Fin d, (c j - (k j : ℝ)) • SymmGAP.toEuc r (v j) := by
              rw [← Finset.sum_sub_distrib]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [sub_smul]
    have hperp_le : ‖Vᗮ.starProjection x‖ ≤ 1 := by
      rw [norm_perpProj_eq_norm_orthoProj hli x]
      exact hu_ball
    have hsum_le : ‖∑ j : Fin d, (c j - (k j : ℝ)) • SymmGAP.toEuc r (v j)‖ ≤
        (1 / 2 : ℝ) * ∑ j : Fin d, ‖SymmGAP.toEuc r (v j)‖ := by
      calc ‖∑ j : Fin d, (c j - (k j : ℝ)) • SymmGAP.toEuc r (v j)‖
          ≤ ∑ j : Fin d, ‖(c j - (k j : ℝ)) • SymmGAP.toEuc r (v j)‖ := norm_sum_le _ _
        _ = ∑ j : Fin d, |c j - (k j : ℝ)| * ‖SymmGAP.toEuc r (v j)‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ j : Fin d, (1 / 2 : ℝ) * ‖SymmGAP.toEuc r (v j)‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_right (abs_sub_round (c j)) (norm_nonneg _)
        _ = (1 / 2 : ℝ) * ∑ j : Fin d, ‖SymmGAP.toEuc r (v j)‖ := by rw [← Finset.mul_sum]
    rw [hx'_eq]
    exact (norm_add_le _ _).trans (add_le_add hperp_le hsum_le)
  have hBq_fin : Bq.Finite := (hlat_fin.image (SymmGAP.orthoProj hli)).subset hBq_sub
  have hBq_nz_fin : (Bq \ {0}).Finite := hBq_fin.subset Set.sdiff_subset
  let F : Finset (EuclideanSpace ℝ (Fin (r - d))) := hBq_nz_fin.toFinset
  have hδ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ w ∈ F, δ ≤ ‖w‖ := by
    by_cases hF : F = ∅
    · exact ⟨1, zero_lt_one, le_rfl, fun w hw ↦ by simp [hF] at hw⟩
    · have hne : F.Nonempty := Finset.ne_empty_iff_nonempty.mp hF
      let m : ℝ := F.inf' hne fun w ↦ ‖w‖
      have hm_pos : 0 < m := by
        dsimp only [m]
        rw [Finset.lt_inf'_iff]
        intro w hw
        have hw_mem : w ∈ Bq \ {0} := hBq_nz_fin.mem_toFinset.mp hw
        exact norm_pos_iff.mpr hw_mem.2
      exact ⟨min 1 m, lt_min zero_lt_one hm_pos, min_le_left _ _,
        fun w hw ↦ (min_le_right 1 m).trans (Finset.inf'_le _ hw)⟩
  obtain ⟨δ, hδ_pos, hδ_le1, hδ_norm⟩ := hδ
  rw [discreteTopology_iff_isOpen_singleton]
  intro y₀
  rw [Metric.isOpen_singleton_iff]
  refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm] at hy
  by_contra hne
  have hdiff_ne : (y : EuclideanSpace ℝ (Fin (r - d))) - y₀ ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hne (Subtype.ext h))
  have hdiff_lat : (y : EuclideanSpace ℝ (Fin (r - d))) - y₀ ∈ SymmGAP.orthoProjLattice hli :=
    (SymmGAP.orthoProjLattice hli).sub_mem y.property y₀.property
  have hdiff_ball : (y : EuclideanSpace ℝ (Fin (r - d))) - y₀ ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (r - d))) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hy.le).trans hδ_le1
  have hdiff_F : (y : EuclideanSpace ℝ (Fin (r - d))) - y₀ ∈ F :=
    hBq_nz_fin.mem_toFinset.mpr ⟨⟨hdiff_ball, hdiff_lat⟩, hdiff_ne⟩
  exact absurd (hδ_norm _ hdiff_F) (not_le_of_gt hy)

/-- The quotient lattice `SymmGAP.orthoProjLattice hli` is a full `ℤ`-lattice in
`EuclideanSpace ℝ (Fin (r - d))`. -/
@[instance]
theorem isZLattice_orthoProjLattice {r d : ℕ} {v : Fin d → (Fin r → ℤ)}
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j))) :
    IsZLattice ℝ (SymmGAP.orthoProjLattice hli) := by
  refine ⟨Submodule.eq_top_iff'.mpr fun y ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin r) := SymmGAP.orthoProjSection hli y
  have hx_eq : x = ∑ i : Fin r, x i • SymmGAP.toEuc r (Pi.single i 1) := by
    ext j
    change EuclideanSpace.proj j x =
      EuclideanSpace.proj j (∑ i : Fin r, x i • SymmGAP.toEuc r (Pi.single i 1))
    simp [map_sum, map_smul, Pi.single_apply]
  have hy_eq : y = ∑ i : Fin r, x i • SymmGAP.orthoProj hli (SymmGAP.toEuc r (Pi.single i 1)) := by
    calc y = SymmGAP.orthoProj hli x := (orthoProj_orthoProjSection hli y).symm
      _ = SymmGAP.orthoProj hli (∑ i : Fin r, x i • SymmGAP.toEuc r (Pi.single i 1)) := by
            rw [← hx_eq]
      _ = ∑ i : Fin r, x i • SymmGAP.orthoProj hli (SymmGAP.toEuc r (Pi.single i 1)) := by
            simp [map_sum, map_smul]
  rw [hy_eq]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (x i) (Submodule.subset_span ?_)
  rw [SetLike.mem_coe, mem_orthoProjLattice_iff]
  exact ⟨Pi.single i 1, rfl⟩

/-- Bounded integer lifting from `SymmGAP.orthoProjLattice hli`: if $u \in \pi(\mathbb{Z}^r)$
lies in $U \cdot \pi(\{x : |x_i| \le L_i\})$ and $|v_{j,i}| \le M L_i$, then $u = \pi(x)$ for an
integer vector $x \in \mathbb{Z}^r$ satisfying $|x_i| \le (U + \frac{d}{2} M) L_i$. -/
theorem exists_lift_orthoProj_le {r d : ℕ} {v : Fin d → (Fin r → ℤ)}
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j)))
    {dims : Fin r → ℝ} {U M : ℝ} (hU : 0 ≤ U) (hM : 0 ≤ M)
    (hv_bound : ∀ j i, |(v j i : ℝ)| ≤ M * dims i)
    {u : EuclideanSpace ℝ (Fin (r - d))}
    (huV : u ∈ U • (SymmGAP.orthoProj hli ''
      {x : EuclideanSpace ℝ (Fin r) | ∀ i, |x i| ≤ dims i}))
    (huΛ : u ∈ SymmGAP.orthoProjLattice hli) :
    ∃ x : Fin r → ℤ,
      SymmGAP.orthoProj hli (SymmGAP.toEuc r x) = u ∧
      ∀ i : Fin r, |(x i : ℝ)| ≤ (U + (d : ℝ) / 2 * M) * dims i := by
  classical
  rcases huV with ⟨w, ⟨y₀, hy₀, rfl⟩, rfl⟩
  let y : EuclideanSpace ℝ (Fin r) := U • y₀
  have hy_proj : SymmGAP.orthoProj hli y = U • SymmGAP.orthoProj hli y₀ := map_smul _ U y₀
  have hy_bound : ∀ i : Fin r, |y i| ≤ U * dims i := fun i ↦ by
    simp only [y, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hU]
    exact mul_le_mul_of_nonneg_left (hy₀ i) hU
  obtain ⟨z, hz⟩ := (mem_orthoProjLattice_iff hli _).mp huΛ
  have hker_mem : SymmGAP.toEuc r z - y ∈
      LinearMap.ker (SymmGAP.orthoProj hli).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hz, hy_proj, sub_self]
  rw [ker_orthoProj hli, orthoSubspace_def] at hker_mem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hker_mem
  let k : Fin d → ℤ := fun j ↦ round (c j)
  let x : Fin r → ℤ := z - ∑ j : Fin d, k j • v j
  refine ⟨x, ?_, fun i ↦ ?_⟩
  · exact (orthoProj_toEuc_sub_sum_smul hli z k).trans hz
  · have hzi : (SymmGAP.toEuc r z) i =
        y i + ∑ j : Fin d, c j * (v j i : ℝ) := by
      have hci := congrArg (EuclideanSpace.proj i) hc
      simp only [map_sum, map_smul, map_sub, smul_eq_mul] at hci
      change ∑ j : Fin d, c j * (SymmGAP.toEuc r (v j)) i = (SymmGAP.toEuc r z) i - y i at hci
      simp only [toEuc_apply] at hci
      rw [toEuc_apply]
      linarith
    have hxi : (x i : ℝ) = y i + ∑ j : Fin d, (c j - (k j : ℝ)) * (v j i : ℝ) := by
      have hcast : (x i : ℝ) = (z i : ℝ) - ∑ j : Fin d, (k j : ℝ) * (v j i : ℝ) := by
        dsimp only [x]
        rw [Pi.sub_apply, Int.cast_sub, Finset.sum_apply, Int.cast_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
      rw [hcast, ← toEuc_apply r z i, hzi, add_sub_assoc]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hsum_abs : |∑ j : Fin d, (c j - (k j : ℝ)) * (v j i : ℝ)| ≤
        ((d : ℝ) / 2 * M) * dims i := by
      rcases hM.eq_or_lt with rfl | _
      · have hv0 : ∀ j : Fin d, (v j i : ℝ) = 0 := fun j ↦
          abs_nonpos_iff.mp (by simpa using hv_bound j i)
        simp [hv0]
      · calc |∑ j : Fin d, (c j - (k j : ℝ)) * (v j i : ℝ)|
            ≤ ∑ j : Fin d, |(c j - (k j : ℝ)) * (v j i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin d, |c j - (k j : ℝ)| * |(v j i : ℝ)| := by
              refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
          _ ≤ ∑ _j : Fin d, (1 / 2 : ℝ) * (M * dims i) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              exact mul_le_mul (abs_sub_round (c j)) (hv_bound j i) (abs_nonneg _) (by norm_num)
          _ = ((d : ℝ) / 2 * M) * dims i := by
              simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
              ring
    rw [hxi]
    calc |y i + ∑ j : Fin d, (c j - (k j : ℝ)) * (v j i : ℝ)|
        ≤ |y i| + |∑ j : Fin d, (c j - (k j : ℝ)) * (v j i : ℝ)| := abs_add_le _ _
      _ ≤ U * dims i + ((d : ℝ) / 2 * M) * dims i := add_le_add (hy_bound i) hsum_abs
      _ = (U + (d : ℝ) / 2 * M) * dims i := by ring

end OrthogonalQuotient

end SymmGAP

end ProbabilityTheory

end
