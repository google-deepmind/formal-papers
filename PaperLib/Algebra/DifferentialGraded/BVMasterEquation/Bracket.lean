module

public import PaperLib.Algebra.DifferentialGraded.BVMasterEquation.Defs

/-!
# BV Odd Poisson Antibracket and the Classical Master Equation

Constructs the canonical odd symplectic Poisson antibracket `bvBracket` on `BVAlgebra R ι₀ ι₁`,
establishes degree closure, graded skew-symmetry, graded left and right Leibniz rules, and the
graded Jacobi identity, and defines `IsClassicalMasterEquation` together with its induced
super-CDGA differential `IsClassicalMasterEquation.isSuperDGAlgebra`.

## Main declarations

- `DifferentialGraded.bvBracket`, `DifferentialGraded.bvBracket_def`,
  `DifferentialGraded.bvBracket_of_mem_left`, `DifferentialGraded.bvBracket_of_mem_zero_left`,
  `DifferentialGraded.isSuperderivation_bvBracket`:
  odd symplectic BV antibracket.
- `DifferentialGraded.bvBracket_mem`, `DifferentialGraded.bvBracket_skew`,
  `DifferentialGraded.bvBracket_mul_right`, `DifferentialGraded.bvBracket_mul_left`,
  `DifferentialGraded.bvBracket_jacobi`,
  `DifferentialGraded.two_nsmul_bvBracket_self_of_mem_one`,
  `DifferentialGraded.bvBracket_self_of_mem_one`:
  super-Poisson algebraic identities.
- `DifferentialGraded.IsClassicalMasterEquation`,
  `DifferentialGraded.IsClassicalMasterEquation.isSuperDGAlgebra`:
  classical master equation `{S, S} = 0` and its induced BV differential.

## References

* Andrey Losev, Dmitrii Sheptunov, Xin Geng, *On induced L-infinity action of diffeomorphisms on
  Cochains*, arXiv:2406.17922 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace DifferentialGraded

open TauCeti Superalgebra

section BVBracket

private lemma isSuperderivation_mulLeft_comp {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ZMod 2 → Submodule R A} [SetLike.GradedMul 𝒜]
    [IsSuperCommutative 𝒜] {p d : ZMod 2} {x : A} (hx : x ∈ 𝒜 p) {D : A →ₗ[R] A}
    (hD : IsSuperderivation 𝒜 d D) :
    IsSuperderivation 𝒜 (p + d) ((LinearMap.mulLeft R x).comp D) := by
  rw [isSuperderivation_iff]
  refine ⟨LinearMap.isHomogeneous_def.mpr fun i a ha ↦ ?_, fun i a ha b ↦ ?_⟩
  · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [show i + (p + d) = p + (i + d) by ring]
    exact SetLike.mul_mem_graded hx (hD.map_mem ha)
  · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hD.leibniz ha b, mul_add, ← mul_assoc, Units.smul_def, mul_smul_comm, ← mul_assoc,
      ← Units.smul_def, IsSuperCommutative.mul_comm_koszul hx ha, Units.smul_def, smul_mul_assoc,
      ← Units.smul_def, smul_smul, mul_assoc, mul_comm (koszulSign d i) (koszulSign p i),
      ← koszulSign_add_left, mul_assoc]

private lemma isSuperderivation_sum {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ZMod 2 → Submodule R A} (d : ZMod 2) (s : Finset ι) (f : ι → A →ₗ[R] A)
    (hf : ∀ i ∈ s, IsSuperderivation 𝒜 d (f i)) :
    IsSuperderivation 𝒜 d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma deriv_parityInvolution_of_mem {R ι₀ ι₁ : Type*} [CommRing R]
    {p : ZMod 2} {F : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ p)
    (D : BVAlgebra R ι₀ ι₁ →ₗ[R] BVAlgebra R ι₀ ι₁) :
    D (parityInvolution (bvGrading R ι₀ ι₁) F) = koszulSign 1 p • D F := by
  rw [← parityTwist_one, parityTwist_apply_of_mem _ 1 hF, koszulSign_comm, Units.smul_def,
    map_zsmul, ← Units.smul_def]

variable {R : Type*} [CommRing R] {ι₀ ι₁ : Type*}

/-- Canonical odd symplectic Poisson antibracket `{F, G}` on `BVAlgebra R ι₀ ι₁`:
for homogeneous `F` of parity `p`,
`∑ i, (∂_{φ^i} F * ∂_{φ_i^*} G + (-1)^p ∂_{φ_i^*} F * ∂_{φ^i} G)`
`- ∑ a, ((-1)^p ∂_{c^a} F * ∂_{c_a^*} G + ∂_{c_a^*} F * ∂_{c^a} G)`. -/
noncomputable def bvBracket [Fintype ι₀] [Fintype ι₁] :
    BVAlgebra R ι₀ ι₁ →ₗ[R] BVAlgebra R ι₀ ι₁ →ₗ[R] BVAlgebra R ι₀ ι₁ where
  toFun F :=
    ∑ i : ι₀,
      ((LinearMap.mulLeft R (bvDerivFieldEven i F)).comp (bvDerivAntifieldEven i) +
        (LinearMap.mulLeft R
          (bvDerivAntifieldEven i (parityInvolution (bvGrading R ι₀ ι₁) F))).comp
          (bvDerivFieldEven i)) -
    ∑ a : ι₁,
      ((LinearMap.mulLeft R
          (bvDerivFieldOdd a (parityInvolution (bvGrading R ι₀ ι₁) F))).comp
          (bvDerivAntifieldOdd a) +
        (LinearMap.mulLeft R (bvDerivAntifieldOdd a F)).comp (bvDerivFieldOdd a))
  map_add' F₁ F₂ := LinearMap.ext fun G ↦ by
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, map_add, add_mul, Finset.sum_add_distrib]
    abel
  map_smul' r F := LinearMap.ext fun G ↦ by
    simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, map_smul,
      smul_mul_assoc, Finset.smul_sum, smul_add, smul_sub]

/-- Definitional formula for `bvBracket`. -/
theorem bvBracket_def [Fintype ι₀] [Fintype ι₁] (F G : BVAlgebra R ι₀ ι₁) :
    bvBracket F G =
      ∑ i : ι₀,
        (bvDerivFieldEven i F * bvDerivAntifieldEven i G +
          bvDerivAntifieldEven i (parityInvolution (bvGrading R ι₀ ι₁) F) *
            bvDerivFieldEven i G) -
      ∑ a : ι₁,
        (bvDerivFieldOdd a (parityInvolution (bvGrading R ι₀ ι₁) F) *
            bvDerivAntifieldOdd a G +
          bvDerivAntifieldOdd a F * bvDerivFieldOdd a G) := by
  simp only [bvBracket, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
    LinearMap.sum_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]

/-- Evaluation of `bvBracket F G` for a homogeneous left argument `F ∈ bvGrading R ι₀ ι₁ p`. -/
theorem bvBracket_of_mem_left [Fintype ι₀] [Fintype ι₁] {p : ZMod 2}
    {F : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ p) (G : BVAlgebra R ι₀ ι₁) :
    bvBracket F G =
      ∑ i : ι₀, (bvDerivFieldEven i F * bvDerivAntifieldEven i G +
        koszulSign 1 p • (bvDerivAntifieldEven i F * bvDerivFieldEven i G)) -
      ∑ a : ι₁, (koszulSign 1 p • (bvDerivFieldOdd a F * bvDerivAntifieldOdd a G) +
        bvDerivAntifieldOdd a F * bvDerivFieldOdd a G) := by
  rw [bvBracket_def]
  simp only [deriv_parityInvolution_of_mem hF, Units.smul_def, smul_mul_assoc]

/-- Evaluation of `bvBracket F G` for an even left argument `F ∈ bvGrading R ι₀ ι₁ 0`. -/
theorem bvBracket_of_mem_zero_left [Fintype ι₀] [Fintype ι₁]
    {F : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ 0) (G : BVAlgebra R ι₀ ι₁) :
    bvBracket F G =
      ∑ i : ι₀, (bvDerivFieldEven i F * bvDerivAntifieldEven i G +
        bvDerivAntifieldEven i F * bvDerivFieldEven i G) -
      ∑ a : ι₁, (bvDerivFieldOdd a F * bvDerivAntifieldOdd a G +
        bvDerivAntifieldOdd a F * bvDerivFieldOdd a G) := by
  simp [bvBracket_of_mem_left hF G]

/-- Unified sum formula for `bvBracket F G` over `ι₀ ⊕ ι₁` when `F` has even parity `0`. -/
theorem bvBracket_of_mem_zero_left_sum [Fintype ι₀] [Fintype ι₁]
    {F : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ 0) (G : BVAlgebra R ι₀ ι₁) :
    bvBracket F G =
      ∑ u : ι₀ ⊕ ι₁, koszulSign (bvCoordParity u) (bvCoordParity u) •
        (bvDerivCoord u F * bvDerivAnti u G + bvDerivAnti u F * bvDerivCoord u G) := by
  rw [bvBracket_of_mem_zero_left hF G, Fintype.sum_sum_type, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [bvCoordParity_inl]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [bvCoordParity_inr, koszulSign_one_one, add_comm]

/-- For homogeneous `F ∈ bvGrading R ι₀ ι₁ p`, `bvBracket F` is a superderivation of parity
`p + 1`. -/
theorem isSuperderivation_bvBracket [Fintype ι₀] [Fintype ι₁] {p : ZMod 2}
    {F : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ p) :
    IsSuperderivation (bvGrading R ι₀ ι₁) (p + 1) (bvBracket F) := by
  have hFp : parityInvolution (bvGrading R ι₀ ι₁) F ∈ bvGrading R ι₀ ι₁ p := by
    simpa using (isHomogeneous_parityInvolution (bvGrading R ι₀ ι₁)).map_mem hF
  have h0 := isSuperderivation_sum (𝒜 := bvGrading R ι₀ ι₁) (p + 1) Finset.univ
    (fun i : ι₀ ↦
      (LinearMap.mulLeft R (bvDerivFieldEven i F)).comp (bvDerivAntifieldEven i) +
      (LinearMap.mulLeft R
        (bvDerivAntifieldEven i (parityInvolution (bvGrading R ι₀ ι₁) F))).comp
        (bvDerivFieldEven i))
    fun i _ ↦ IsSuperderivation.add
      (by
        have hx : bvDerivFieldEven i F ∈ bvGrading R ι₀ ι₁ (p + 0) :=
          (isSuperderivation_bvDerivFieldEven i).map_mem hF
        rw [show p + 1 = (p + 0) + 1 by ring]
        exact isSuperderivation_mulLeft_comp hx (isSuperderivation_bvDerivAntifieldEven i))
      (by
        have hx := (isSuperderivation_bvDerivAntifieldEven i).map_mem hFp
        rw [show p + 1 = (p + 1) + 0 by ring]
        exact isSuperderivation_mulLeft_comp hx (isSuperderivation_bvDerivFieldEven i))
  have h1 := isSuperderivation_sum (𝒜 := bvGrading R ι₀ ι₁) (p + 1) Finset.univ
    (fun a : ι₁ ↦
      (LinearMap.mulLeft R
        (bvDerivFieldOdd a (parityInvolution (bvGrading R ι₀ ι₁) F))).comp
        (bvDerivAntifieldOdd a) +
      (LinearMap.mulLeft R (bvDerivAntifieldOdd a F)).comp (bvDerivFieldOdd a))
    fun a _ ↦ IsSuperderivation.add
      (by
        have hx := (isSuperderivation_bvDerivFieldOdd a).map_mem hFp
        rw [show p + 1 = (p + 1) + 0 by ring]
        exact isSuperderivation_mulLeft_comp hx (isSuperderivation_bvDerivAntifieldOdd a))
      (by
        have hx : bvDerivAntifieldOdd a F ∈ bvGrading R ι₀ ι₁ (p + 0) :=
          (isSuperderivation_bvDerivAntifieldOdd a).map_mem hF
        rw [show p + 1 = (p + 0) + 1 by ring]
        exact isSuperderivation_mulLeft_comp hx (isSuperderivation_bvDerivFieldOdd a))
  exact h0.sub h1

/-- Degree closure of `bvBracket`: if `F ∈ bvGrading p` and `G ∈ bvGrading q`, then
`bvBracket F G ∈ bvGrading (p + q + 1)`. -/
theorem bvBracket_mem [Fintype ι₀] [Fintype ι₁] {p q : ZMod 2}
    {F G : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ p) (hG : G ∈ bvGrading R ι₀ ι₁ q) :
    bvBracket F G ∈ bvGrading R ι₀ ι₁ (p + q + 1) := by
  have hm := (isSuperderivation_bvBracket hF).map_mem hG
  rwa [show q + (p + 1) = p + q + 1 by ring] at hm

/-- Graded skew-symmetry of `bvBracket`:
`bvBracket G F = -(koszulSign (p + 1) (q + 1) • bvBracket F G)`. -/
theorem bvBracket_skew [Fintype ι₀] [Fintype ι₁] {p q : ZMod 2}
    {F G : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ p) (hG : G ∈ bvGrading R ι₀ ι₁ q) :
    bvBracket G F = -(koszulSign (p + 1) (q + 1) • bvBracket F G) := by
  rw [bvBracket_of_mem_left hG F, bvBracket_of_mem_left hF G,
    smul_sub, Finset.smul_sum, Finset.smul_sum]
  have hswap0 : ∀ i : ι₀,
      bvDerivFieldEven i G * bvDerivAntifieldEven i F +
        koszulSign 1 q • (bvDerivAntifieldEven i G * bvDerivFieldEven i F) =
      -(koszulSign (p + 1) (q + 1) •
        (bvDerivFieldEven i F * bvDerivAntifieldEven i G +
          koszulSign 1 p • (bvDerivAntifieldEven i F * bvDerivFieldEven i G))) := fun i ↦ by
    have hF0 : bvDerivFieldEven i F ∈ bvGrading R ι₀ ι₁ p := by
      simpa using (isSuperderivation_bvDerivFieldEven i).map_mem hF
    have hF1 := (isSuperderivation_bvDerivAntifieldEven i).map_mem hF
    have hG0 : bvDerivFieldEven i G ∈ bvGrading R ι₀ ι₁ q := by
      simpa using (isSuperderivation_bvDerivFieldEven i).map_mem hG
    have hG1 := (isSuperderivation_bvDerivAntifieldEven i).map_mem hG
    rw [IsSuperCommutative.mul_comm_koszul hG0 hF1,
      IsSuperCommutative.mul_comm_koszul hG1 hF0, smul_add, smul_smul, smul_smul]
    rcases eq_zero_or_eq_one p with rfl | rfl <;> rcases eq_zero_or_eq_one q with rfl | rfl <;>
      simp only [zero_add, show (1 : ZMod 2) + 1 = 0 by decide,
        koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one,
        mul_one, mul_neg, one_smul, Units.neg_smul] <;> abel
  have hswap1 : ∀ a : ι₁,
      koszulSign 1 q • (bvDerivFieldOdd a G * bvDerivAntifieldOdd a F) +
        bvDerivAntifieldOdd a G * bvDerivFieldOdd a F =
      -(koszulSign (p + 1) (q + 1) •
        (koszulSign 1 p • (bvDerivFieldOdd a F * bvDerivAntifieldOdd a G) +
          bvDerivAntifieldOdd a F * bvDerivFieldOdd a G)) := fun a ↦ by
    have hF1 := (isSuperderivation_bvDerivFieldOdd a).map_mem hF
    have hF0 : bvDerivAntifieldOdd a F ∈ bvGrading R ι₀ ι₁ p := by
      simpa using (isSuperderivation_bvDerivAntifieldOdd a).map_mem hF
    have hG1 := (isSuperderivation_bvDerivFieldOdd a).map_mem hG
    have hG0 : bvDerivAntifieldOdd a G ∈ bvGrading R ι₀ ι₁ q := by
      simpa using (isSuperderivation_bvDerivAntifieldOdd a).map_mem hG
    rw [IsSuperCommutative.mul_comm_koszul hG1 hF0,
      IsSuperCommutative.mul_comm_koszul hG0 hF1, smul_add, smul_smul, smul_smul]
    rcases eq_zero_or_eq_one p with rfl | rfl <;> rcases eq_zero_or_eq_one q with rfl | rfl <;>
      simp only [zero_add, show (1 : ZMod 2) + 1 = 0 by decide,
        koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one,
        mul_one, mul_neg, one_smul, Units.neg_smul] <;> abel
  simp_rw [hswap0, hswap1, Finset.sum_neg_distrib]; abel

/-- Right graded Leibniz rule for `bvBracket`:
`{F, G * H} = {F, G} * H + (-1)^((p + 1) * q) • (G * {F, H})`. -/
theorem bvBracket_mul_right [Fintype ι₀] [Fintype ι₁] {p q : ZMod 2}
    {F G : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ p) (hG : G ∈ bvGrading R ι₀ ι₁ q)
    (H : BVAlgebra R ι₀ ι₁) :
    bvBracket F (G * H) =
      bvBracket F G * H + koszulSign (p + 1) q • (G * bvBracket F H) :=
  (isSuperderivation_bvBracket hF).leibniz hG H

/-- Left graded Leibniz rule for `bvBracket`:
`{F * G, H} = F * {G, H} + (-1)^(p * q) • (G * {F, H})`. -/
theorem bvBracket_mul_left [Fintype ι₀] [Fintype ι₁] {p q : ZMod 2}
    {F G : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ p) (hG : G ∈ bvGrading R ι₀ ι₁ q)
    (H : BVAlgebra R ι₀ ι₁) :
    bvBracket (F * G) H =
      F * bvBracket G H + koszulSign p q • (G * bvBracket F H) := by
  have hhom : ∀ {r : ZMod 2} {K : BVAlgebra R ι₀ ι₁}, K ∈ bvGrading R ι₀ ι₁ r →
      bvBracket (F * G) K = F * bvBracket G K + koszulSign p q • (G * bvBracket F K) := by
    intro r K hK
    have hFG : F * G ∈ bvGrading R ι₀ ι₁ (p + q) := SetLike.mul_mem_graded hF hG
    have hKF := bvBracket_mem hK hF
    rw [bvBracket_skew hK hFG, bvBracket_mul_right hK hF G, smul_add, smul_smul,
      bvBracket_skew hK hG, bvBracket_skew hK hF]
    simp only [Units.smul_def, mul_neg, mul_smul_comm, smul_neg, smul_smul]
    rw [IsSuperCommutative.mul_comm_koszul hG hKF, Units.smul_def, smul_smul]
    rcases eq_zero_or_eq_one p with rfl | rfl <;>
      rcases eq_zero_or_eq_one q with rfl | rfl <;>
      rcases eq_zero_or_eq_one r with rfl | rfl <;>
      simp [show (1 + 1 : ZMod 2) = 0 by decide]
  rw [← proj_zero_add_proj_one (bvGrading R ι₀ ι₁) H, map_add, map_add, map_add,
    hhom (proj_mem _ 0 H), hhom (proj_mem _ 1 H), mul_add, mul_add, smul_add]
  abel

@[simp, grind =] theorem bvBracket_one_left [Fintype ι₀] [Fintype ι₁]
    (G : BVAlgebra R ι₀ ι₁) : bvBracket (1 : BVAlgebra R ι₀ ι₁) G = 0 := by
  have h1 : (1 : BVAlgebra R ι₀ ι₁) ∈ bvGrading R ι₀ ι₁ 0 := SetLike.one_mem_graded _
  rw [bvBracket_of_mem_zero_left h1 G]
  simp [(isSuperderivation_bvDerivFieldEven (R := R) (ι₀ := ι₀) (ι₁ := ι₁) _).map_one,
    (isSuperderivation_bvDerivAntifieldEven (R := R) (ι₀ := ι₀) (ι₁ := ι₁) _).map_one,
    (isSuperderivation_bvDerivFieldOdd (R := R) (ι₀ := ι₀) (ι₁ := ι₁) _).map_one,
    (isSuperderivation_bvDerivAntifieldOdd (R := R) (ι₀ := ι₀) (ι₁ := ι₁) _).map_one]

@[simp, grind =] theorem bvBracket_one_right [Fintype ι₀] [Fintype ι₁]
    (F : BVAlgebra R ι₀ ι₁) : bvBracket F (1 : BVAlgebra R ι₀ ι₁) = 0 := by
  have hhom : ∀ {p : ZMod 2} {x : BVAlgebra R ι₀ ι₁}, x ∈ bvGrading R ι₀ ι₁ p →
      bvBracket x (1 : BVAlgebra R ι₀ ι₁) = 0 := fun hx ↦
    (isSuperderivation_bvBracket hx).map_one
  rw [← proj_zero_add_proj_one (bvGrading R ι₀ ι₁) F, map_add, LinearMap.add_apply,
    hhom (proj_mem _ 0 F), hhom (proj_mem _ 1 F), add_zero]

theorem bvBracket_evenField_right [Fintype ι₀] [Fintype ι₁] {p : ZMod 2}
    {F : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ p) (k : ι₀) :
    bvBracket F (bvEvenField k) = koszulSign 1 p • bvDerivAntifieldEven k F := by
  classical
  rw [bvBracket_of_mem_left hF (bvEvenField k)]
  simp only [bvDerivAntifieldEven_evenField, mul_zero, zero_add, bvDerivFieldOdd_evenField,
    bvDerivAntifieldOdd_evenField, smul_zero, add_zero, Finset.sum_const_zero, sub_zero]
  exact (Finset.sum_eq_single k (fun _ _ h ↦ by simp [h.symm])
    (fun h ↦ absurd (Finset.mem_univ k) h)).trans (by simp)

theorem bvBracket_evenAntifield_right [Fintype ι₀] [Fintype ι₁] {p : ZMod 2}
    {F : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ p) (k : ι₀) :
    bvBracket F (bvEvenAntifield k) = bvDerivFieldEven k F := by
  classical
  rw [bvBracket_of_mem_left hF (bvEvenAntifield k)]
  simp only [bvDerivFieldEven_evenAntifield, mul_zero, bvDerivFieldOdd_evenAntifield,
    bvDerivAntifieldOdd_evenAntifield, smul_zero, add_zero, Finset.sum_const_zero, sub_zero]
  exact (Finset.sum_eq_single k (fun _ _ h ↦ by simp [h.symm])
    (fun h ↦ absurd (Finset.mem_univ k) h)).trans (by simp)

theorem bvBracket_oddField_right [Fintype ι₀] [Fintype ι₁] {p : ZMod 2}
    {F : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ p) (b : ι₁) :
    bvBracket F (bvOddField b) = -bvDerivAntifieldOdd b F := by
  classical
  rw [bvBracket_of_mem_left hF (bvOddField b)]
  simp only [bvDerivAntifieldEven_oddField, bvDerivFieldEven_oddField, mul_zero, smul_zero,
    add_zero, Finset.sum_const_zero, zero_sub, bvDerivAntifieldOdd_oddField]
  congr 1
  exact (Finset.sum_eq_single b (fun _ _ h ↦ by simp [h.symm])
    (fun h ↦ absurd (Finset.mem_univ b) h)).trans (by simp)

theorem bvBracket_oddAntifield_right [Fintype ι₀] [Fintype ι₁] {p : ZMod 2}
    {F : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ p) (b : ι₁) :
    bvBracket F (bvOddAntifield b) = -(koszulSign 1 p • bvDerivFieldOdd b F) := by
  classical
  rw [bvBracket_of_mem_left hF (bvOddAntifield b)]
  simp only [bvDerivAntifieldEven_oddAntifield, bvDerivFieldEven_oddAntifield, mul_zero,
    smul_zero, add_zero, Finset.sum_const_zero, zero_sub, bvDerivFieldOdd_oddAntifield]
  congr 1
  exact (Finset.sum_eq_single b (fun _ _ h ↦ by simp [h.symm])
    (fun h ↦ absurd (Finset.mem_univ b) h)).trans (by simp)

private lemma even_deriv_bvBracket [Fintype ι₀] [Fintype ι₁]
    (D : BVAlgebra R ι₀ ι₁ →ₗ[R] BVAlgebra R ι₀ ι₁)
    (hD : IsSuperderivation (bvGrading R ι₀ ι₁) 0 D)
    {p : ZMod 2} {F : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ p) (G : BVAlgebra R ι₀ ι₁)
    (hc0 : ∀ i x, D (bvDerivFieldEven i x) = bvDerivFieldEven i (D x))
    (hc1 : ∀ i x, D (bvDerivAntifieldEven i x) = bvDerivAntifieldEven i (D x))
    (hd0 : ∀ a x, D (bvDerivFieldOdd a x) = bvDerivFieldOdd a (D x))
    (hd1 : ∀ a x, D (bvDerivAntifieldOdd a x) = bvDerivAntifieldOdd a (D x)) :
    D (bvBracket F G) = bvBracket (D F) G + bvBracket F (D G) := by
  have hDF : D F ∈ bvGrading R ι₀ ι₁ p := by simpa using hD.map_mem hF
  rw [bvBracket_of_mem_left hF G, bvBracket_of_mem_left hDF G, bvBracket_of_mem_left hF (D G),
    map_sub, map_sum, map_sum]
  have hf0 : ∀ i : ι₀, D (bvDerivFieldEven i F * bvDerivAntifieldEven i G +
      koszulSign 1 p • (bvDerivAntifieldEven i F * bvDerivFieldEven i G)) =
      (bvDerivFieldEven i (D F) * bvDerivAntifieldEven i G +
        koszulSign 1 p • (bvDerivAntifieldEven i (D F) * bvDerivFieldEven i G)) +
      (bvDerivFieldEven i F * bvDerivAntifieldEven i (D G) +
        koszulSign 1 p • (bvDerivAntifieldEven i F * bvDerivFieldEven i (D G))) := fun i ↦ by
    have hF0 : bvDerivFieldEven i F ∈ bvGrading R ι₀ ι₁ p := by
      simpa using (isSuperderivation_bvDerivFieldEven i).map_mem hF
    have hF1 := (isSuperderivation_bvDerivAntifieldEven i).map_mem hF
    rw [map_add, Units.smul_def, map_zsmul, ← Units.smul_def, hD.leibniz hF0, hD.leibniz hF1,
      hc0, hc1, hc1, hc0]
    simp only [koszulSign_zero_left, one_smul, smul_add]; abel
  have hf1 : ∀ a : ι₁, D (koszulSign 1 p • (bvDerivFieldOdd a F * bvDerivAntifieldOdd a G) +
      bvDerivAntifieldOdd a F * bvDerivFieldOdd a G) =
      (koszulSign 1 p • (bvDerivFieldOdd a (D F) * bvDerivAntifieldOdd a G) +
        bvDerivAntifieldOdd a (D F) * bvDerivFieldOdd a G) +
      (koszulSign 1 p • (bvDerivFieldOdd a F * bvDerivAntifieldOdd a (D G)) +
        bvDerivAntifieldOdd a F * bvDerivFieldOdd a (D G)) := fun a ↦ by
    have hF1 := (isSuperderivation_bvDerivFieldOdd a).map_mem hF
    have hF0 : bvDerivAntifieldOdd a F ∈ bvGrading R ι₀ ι₁ p := by
      simpa using (isSuperderivation_bvDerivAntifieldOdd a).map_mem hF
    rw [map_add, Units.smul_def, map_zsmul, ← Units.smul_def, hD.leibniz hF1, hD.leibniz hF0,
      hd0, hd1, hd1, hd0]
    simp only [koszulSign_zero_left, one_smul, smul_add]; abel
  simp_rw [hf0, hf1, Finset.sum_add_distrib]; abel

private lemma odd_deriv_bvBracket [Fintype ι₀] [Fintype ι₁]
    (D : BVAlgebra R ι₀ ι₁ →ₗ[R] BVAlgebra R ι₀ ι₁)
    (hD : IsSuperderivation (bvGrading R ι₀ ι₁) 1 D)
    {p : ZMod 2} {F : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ p) (G : BVAlgebra R ι₀ ι₁)
    (hc0 : ∀ i x, D (bvDerivFieldEven i x) = bvDerivFieldEven i (D x))
    (hc1 : ∀ i x, D (bvDerivAntifieldEven i x) = -bvDerivAntifieldEven i (D x))
    (hd0 : ∀ a x, D (bvDerivFieldOdd a x) = -bvDerivFieldOdd a (D x))
    (hd1 : ∀ a x, D (bvDerivAntifieldOdd a x) = bvDerivAntifieldOdd a (D x)) :
    D (bvBracket F G) = bvBracket (D F) G + koszulSign 1 (p + 1) • bvBracket F (D G) := by
  have hDF := hD.map_mem hF
  rw [bvBracket_of_mem_left hF G, bvBracket_of_mem_left hDF G, bvBracket_of_mem_left hF (D G),
    map_sub, map_sum, map_sum, smul_sub, Finset.smul_sum, Finset.smul_sum]
  have hf0 : ∀ i : ι₀, D (bvDerivFieldEven i F * bvDerivAntifieldEven i G +
      koszulSign 1 p • (bvDerivAntifieldEven i F * bvDerivFieldEven i G)) =
      (bvDerivFieldEven i (D F) * bvDerivAntifieldEven i G +
        koszulSign 1 (p + 1) • (bvDerivAntifieldEven i (D F) * bvDerivFieldEven i G)) +
      koszulSign 1 (p + 1) • (bvDerivFieldEven i F * bvDerivAntifieldEven i (D G) +
        koszulSign 1 p • (bvDerivAntifieldEven i F * bvDerivFieldEven i (D G))) := fun i ↦ by
    have hF0 : bvDerivFieldEven i F ∈ bvGrading R ι₀ ι₁ p := by
      simpa using (isSuperderivation_bvDerivFieldEven i).map_mem hF
    have hF1 := (isSuperderivation_bvDerivAntifieldEven i).map_mem hF
    rw [map_add, Units.smul_def, map_zsmul, ← Units.smul_def, hD.leibniz hF0, hD.leibniz hF1,
      hc0, hc1, hc1, hc0, mul_neg, neg_mul]
    rcases eq_zero_or_eq_one p with rfl | rfl
    · simp; abel
    · rw [show (1 : ZMod 2) + 1 = 0 by decide]; simp; abel
  have hf1 : ∀ a : ι₁, D (koszulSign 1 p • (bvDerivFieldOdd a F * bvDerivAntifieldOdd a G) +
      bvDerivAntifieldOdd a F * bvDerivFieldOdd a G) =
      (koszulSign 1 (p + 1) • (bvDerivFieldOdd a (D F) * bvDerivAntifieldOdd a G) +
        bvDerivAntifieldOdd a (D F) * bvDerivFieldOdd a G) +
      koszulSign 1 (p + 1) • (koszulSign 1 p • (bvDerivFieldOdd a F * bvDerivAntifieldOdd a (D G)) +
        bvDerivAntifieldOdd a F * bvDerivFieldOdd a (D G)) := fun a ↦ by
    have hF1 := (isSuperderivation_bvDerivFieldOdd a).map_mem hF
    have hF0 : bvDerivAntifieldOdd a F ∈ bvGrading R ι₀ ι₁ p := by
      simpa using (isSuperderivation_bvDerivAntifieldOdd a).map_mem hF
    rw [map_add, Units.smul_def, map_zsmul, ← Units.smul_def, hD.leibniz hF1, hD.leibniz hF0,
      hd0, hd1, hd1, hd0, mul_neg, neg_mul]
    rcases eq_zero_or_eq_one p with rfl | rfl
    · simp; abel
    · rw [show (1 : ZMod 2) + 1 = 0 by decide]; simp; abel
  simp_rw [hf0, hf1, Finset.sum_add_distrib]; abel

private lemma bvDerivFieldEven_bvBracket [Fintype ι₀] [Fintype ι₁] (k : ι₀) {p : ZMod 2}
    {F : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ p) (G : BVAlgebra R ι₀ ι₁) :
    bvDerivFieldEven k (bvBracket F G) =
      bvBracket (bvDerivFieldEven k F) G + bvBracket F (bvDerivFieldEven k G) :=
  even_deriv_bvBracket (bvDerivFieldEven k) (isSuperderivation_bvDerivFieldEven k) hF G
    (fun _ _ ↦ evenPDeriv_comm (R := R) (α := ι₀ ⊕ ι₁) (β := ι₁ ⊕ ι₀) _ _ _)
    (fun _ _ ↦ evenPDeriv_oddPDeriv_comm (R := R) (α := ι₀ ⊕ ι₁) (β := ι₁ ⊕ ι₀) _ _ _)
    (fun _ _ ↦ evenPDeriv_oddPDeriv_comm (R := R) (α := ι₀ ⊕ ι₁) (β := ι₁ ⊕ ι₀) _ _ _)
    (fun _ _ ↦ evenPDeriv_comm (R := R) (α := ι₀ ⊕ ι₁) (β := ι₁ ⊕ ι₀) _ _ _)

private lemma bvDerivAntifieldOdd_bvBracket [Fintype ι₀] [Fintype ι₁] (b : ι₁) {p : ZMod 2}
    {F : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ p) (G : BVAlgebra R ι₀ ι₁) :
    bvDerivAntifieldOdd b (bvBracket F G) =
      bvBracket (bvDerivAntifieldOdd b F) G + bvBracket F (bvDerivAntifieldOdd b G) :=
  even_deriv_bvBracket (bvDerivAntifieldOdd b) (isSuperderivation_bvDerivAntifieldOdd b) hF G
    (fun _ _ ↦ evenPDeriv_comm (R := R) (α := ι₀ ⊕ ι₁) (β := ι₁ ⊕ ι₀) _ _ _)
    (fun _ _ ↦ evenPDeriv_oddPDeriv_comm (R := R) (α := ι₀ ⊕ ι₁) (β := ι₁ ⊕ ι₀) _ _ _)
    (fun _ _ ↦ evenPDeriv_oddPDeriv_comm (R := R) (α := ι₀ ⊕ ι₁) (β := ι₁ ⊕ ι₀) _ _ _)
    (fun _ _ ↦ evenPDeriv_comm (R := R) (α := ι₀ ⊕ ι₁) (β := ι₁ ⊕ ι₀) _ _ _)

private lemma bvDerivAntifieldEven_bvBracket [Fintype ι₀] [Fintype ι₁] (k : ι₀) {p : ZMod 2}
    {F : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ p) (G : BVAlgebra R ι₀ ι₁) :
    bvDerivAntifieldEven k (bvBracket F G) = bvBracket (bvDerivAntifieldEven k F) G +
        koszulSign 1 (p + 1) • bvBracket F (bvDerivAntifieldEven k G) :=
  odd_deriv_bvBracket (bvDerivAntifieldEven k) (isSuperderivation_bvDerivAntifieldEven k) hF G
    (fun _ _ ↦ (evenPDeriv_oddPDeriv_comm (R := R) (α := ι₀ ⊕ ι₁) (β := ι₁ ⊕ ι₀) _ _ _).symm)
    (fun _ _ ↦ oddPDeriv_comm (R := R) (α := ι₀ ⊕ ι₁) (β := ι₁ ⊕ ι₀) _ _ _)
    (fun _ _ ↦ oddPDeriv_comm (R := R) (α := ι₀ ⊕ ι₁) (β := ι₁ ⊕ ι₀) _ _ _)
    (fun _ _ ↦ (evenPDeriv_oddPDeriv_comm (R := R) (α := ι₀ ⊕ ι₁) (β := ι₁ ⊕ ι₀) _ _ _).symm)

private lemma bvDerivFieldOdd_bvBracket [Fintype ι₀] [Fintype ι₁] (b : ι₁) {p : ZMod 2}
    {F : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ p) (G : BVAlgebra R ι₀ ι₁) :
    bvDerivFieldOdd b (bvBracket F G) = bvBracket (bvDerivFieldOdd b F) G +
        koszulSign 1 (p + 1) • bvBracket F (bvDerivFieldOdd b G) :=
  odd_deriv_bvBracket (bvDerivFieldOdd b) (isSuperderivation_bvDerivFieldOdd b) hF G
    (fun _ _ ↦ (evenPDeriv_oddPDeriv_comm (R := R) (α := ι₀ ⊕ ι₁) (β := ι₁ ⊕ ι₀) _ _ _).symm)
    (fun _ _ ↦ oddPDeriv_comm (R := R) (α := ι₀ ⊕ ι₁) (β := ι₁ ⊕ ι₀) _ _ _)
    (fun _ _ ↦ oddPDeriv_comm (R := R) (α := ι₀ ⊕ ι₁) (β := ι₁ ⊕ ι₀) _ _ _)
    (fun _ _ ↦ (evenPDeriv_oddPDeriv_comm (R := R) (α := ι₀ ⊕ ι₁) (β := ι₁ ⊕ ι₀) _ _ _).symm)

/-- **Graded Jacobi identity** for the BV odd Poisson antibracket:
`{F, {G, H}} = {{F, G}, H} + (-1)^((p + 1) * (q + 1)) • {G, {F, H}}`. -/
theorem bvBracket_jacobi [Fintype ι₀] [Fintype ι₁] {p q : ZMod 2}
    {F G : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ p) (hG : G ∈ bvGrading R ι₀ ι₁ q)
    (H : BVAlgebra R ι₀ ι₁) :
    bvBracket F (bvBracket G H) =
      bvBracket (bvBracket F G) H + koszulSign (p + 1) (q + 1) • bvBracket G (bvBracket F H) := by
  have hpq1 : (p + 1) + (q + 1) = p + q := by
    rw [show (p + 1) + (q + 1) = p + q + (1 + 1) by ring, show (1 + 1 : ZMod 2) = 0 by decide,
      add_zero]
  have hpq2 : (p + q + 1) + 1 = p + q := by
    rw [add_assoc, show (1 + 1 : ZMod 2) = 0 by decide, add_zero]
  have hD₁ :=
    hpq1 ▸ (isSuperderivation_bvBracket hF).supercommutator (isSuperderivation_bvBracket hG)
  have hD₂ := hpq2 ▸ isSuperderivation_bvBracket (bvBracket_mem hF hG)
  have hgen := eq_of_isSuperderivation_semiFree (R := R) hD₁ hD₂
    (Sum.rec
      (fun k ↦ by
        rw [← bvEvenField_def, supercommutator_linearMap_apply, bvBracket_evenField_right hG k,
          bvBracket_evenField_right hF k, bvBracket_evenField_right (bvBracket_mem hF hG) k,
          LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
          bvDerivAntifieldEven_bvBracket k hF G,
          bvBracket_skew ((isSuperderivation_bvDerivAntifieldEven k).map_mem hF) hG]
        rcases eq_zero_or_eq_one p with rfl | rfl <;> rcases eq_zero_or_eq_one q with rfl | rfl <;>
          simp [show (1 + 1 : ZMod 2) = 0 by decide] <;> abel)
      (fun b ↦ by
        rw [← bvOddAntifield_def, supercommutator_linearMap_apply,
          bvBracket_oddAntifield_right hG b, bvBracket_oddAntifield_right hF b,
          bvBracket_oddAntifield_right (bvBracket_mem hF hG) b, map_neg, map_neg,
          LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
          bvDerivFieldOdd_bvBracket b hF G,
          bvBracket_skew ((isSuperderivation_bvDerivFieldOdd b).map_mem hF) hG]
        rcases eq_zero_or_eq_one p with rfl | rfl <;> rcases eq_zero_or_eq_one q with rfl | rfl <;>
          simp [show (1 + 1 : ZMod 2) = 0 by decide] <;> abel))
    (Sum.rec
      (fun b ↦ by
        rw [← bvOddField_def, supercommutator_linearMap_apply, bvBracket_oddField_right hG b,
          bvBracket_oddField_right hF b, bvBracket_oddField_right (bvBracket_mem hF hG) b,
          map_neg, map_neg, bvDerivAntifieldOdd_bvBracket b hF G,
          bvBracket_skew (by simpa using (isSuperderivation_bvDerivAntifieldOdd b).map_mem hF) hG]
        rcases eq_zero_or_eq_one p with rfl | rfl <;> rcases eq_zero_or_eq_one q with rfl | rfl <;>
          simp [show (1 + 1 : ZMod 2) = 0 by decide] <;> abel)
      (fun k ↦ by
        rw [← bvEvenAntifield_def, supercommutator_linearMap_apply,
          bvBracket_evenAntifield_right hG k, bvBracket_evenAntifield_right hF k,
          bvBracket_evenAntifield_right (bvBracket_mem hF hG) k,
          bvDerivFieldEven_bvBracket k hF G,
          bvBracket_skew (by simpa using (isSuperderivation_bvDerivFieldEven k).map_mem hF) hG]
        rcases eq_zero_or_eq_one p with rfl | rfl <;> rcases eq_zero_or_eq_one q with rfl | rfl <;>
          simp [show (1 + 1 : ZMod 2) = 0 by decide] <;> abel))
  have heq := LinearMap.congr_fun hgen H
  rw [supercommutator_linearMap_apply] at heq
  exact eq_add_of_sub_eq heq

/-- The BV bracket of a scalar `algebraMap R _ r` on the left vanishes. -/
@[grind =] theorem bvBracket_algebraMap_left [Fintype ι₀] [Fintype ι₁]
    (r : R) (G : BVAlgebra R ι₀ ι₁) :
    bvBracket (algebraMap R (BVAlgebra R ι₀ ι₁) r) G = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, bvBracket_one_left,
    smul_zero]

/-- The BV bracket of a scalar `algebraMap R _ r` on the right vanishes. -/
@[grind =] theorem bvBracket_algebraMap_right [Fintype ι₀] [Fintype ι₁]
    (F : BVAlgebra R ι₀ ι₁) (r : R) :
    bvBracket F (algebraMap R (BVAlgebra R ι₀ ι₁) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, bvBracket_one_right, smul_zero]

/-- On an odd element `F ∈ bvGrading R ι₀ ι₁ 1`, `2 • bvBracket F F = 0`. -/
theorem two_nsmul_bvBracket_self_of_mem_one [Fintype ι₀] [Fintype ι₁]
    {F : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ 1) :
    2 • bvBracket F F = 0 := by
  have h := bvBracket_skew hF hF
  simp only [show (1 : ZMod 2) + 1 = 0 by decide, koszulSign_zero_left, one_smul] at h
  rw [two_nsmul, add_eq_zero_iff_eq_neg]; exact h

/-- When `2` is invertible in `R`, `bvBracket F F = 0` for every odd element `F`. -/
theorem bvBracket_self_of_mem_one [Invertible (2 : R)] [Fintype ι₀] [Fintype ι₁]
    {F : BVAlgebra R ι₀ ι₁} (hF : F ∈ bvGrading R ι₀ ι₁ 1) :
    bvBracket F F = 0 := by
  have h2 : (2 : R) • bvBracket F F = 0 := by
    rw [ofNat_smul_eq_nsmul]; exact two_nsmul_bvBracket_self_of_mem_one hF
  calc
    bvBracket F F = (⅟(2 : R) * 2) • bvBracket F F := by rw [invOf_mul_self, one_smul]
    _ = ⅟(2 : R) • ((2 : R) • bvBracket F F) := mul_smul _ _ _
    _ = 0 := by rw [h2, smul_zero]

/-- **Classical Master Equation (CME)** for an element `S : BVAlgebra R ι₀ ι₁`: `{S, S} = 0`. -/
def IsClassicalMasterEquation [Fintype ι₀] [Fintype ι₁] (S : BVAlgebra R ι₀ ι₁) : Prop :=
  bvBracket S S = 0

/-- Definitional formula for `IsClassicalMasterEquation`. -/
theorem isClassicalMasterEquation_def [Fintype ι₀] [Fintype ι₁] (S : BVAlgebra R ι₀ ι₁) :
    IsClassicalMasterEquation S = (bvBracket S S = 0) := rfl

/-- Characterization of `IsClassicalMasterEquation`. -/
@[simp, grind =]
theorem isClassicalMasterEquation_iff [Fintype ι₀] [Fintype ι₁] {S : BVAlgebra R ι₀ ι₁} :
    IsClassicalMasterEquation S ↔ bvBracket S S = 0 := Iff.rfl

/-- Over a commutative ring with `2` invertible, any even solution `S ∈ bvGrading 0` to the
classical master equation equips `BVAlgebra R ι₀ ι₁` with a supercommutative DG algebra
differential `bvBracket S` of parity `1`. -/
theorem IsClassicalMasterEquation.isSuperDGAlgebra [Invertible (2 : R)] [Fintype ι₀]
    [Fintype ι₁] {S : BVAlgebra R ι₀ ι₁} (hS0 : S ∈ bvGrading R ι₀ ι₁ 0)
    (hCME : IsClassicalMasterEquation S) :
    IsSuperDGAlgebra (bvGrading R ι₀ ι₁) (bvBracket S) := by
  rw [isSuperDGAlgebra_iff]
  refine ⟨by simpa using isSuperderivation_bvBracket hS0, fun H ↦ ?_⟩
  have hJ := bvBracket_jacobi hS0 hS0 H
  rw [isClassicalMasterEquation_iff.mp hCME, map_zero, LinearMap.zero_apply, zero_add,
    zero_add, koszulSign_one_one, Units.neg_smul, one_smul, eq_neg_iff_add_eq_zero,
    ← two_nsmul] at hJ
  have h2 : (2 : R) • bvBracket S (bvBracket S H) = 0 := by
    rw [ofNat_smul_eq_nsmul]; exact hJ
  calc
    bvBracket S (bvBracket S H) = (⅟(2 : R) * 2) • bvBracket S (bvBracket S H) := by
      rw [invOf_mul_self, one_smul]
    _ = ⅟(2 : R) • ((2 : R) • bvBracket S (bvBracket S H)) := mul_smul _ _ _
    _ = 0 := by rw [h2, smul_zero]

end BVBracket

end DifferentialGraded
