module

public import PaperLib.Geometry.BlaschkePetkantschin.LinearBlaschkePetkantschin
public import PaperLib.Geometry.BlaschkePetkantschin.RelativeGrassmannian
public import PaperLib.Geometry.BlaschkePetkantschin.SubspaceIntersection

/-!
# Linear Intersection Blaschke–Petkantschin Formula (Schneider–Weil Theorem 7.2.5)

This module proves that the Haar probability measure `probMeasure n n le_rfl` on the top-dimensional
Grassmannian `Grassmannian n n` is the Dirac mass at `stdCoord n n le_rfl`, and establishes the
linear intersection Blaschke–Petkantschin disintegration formula
`EuclideanSpace.Grassmannian.lintegral_inter_blaschke_petkantschin` (Schneider–Weil 2008,
Theorem 7.2.5) for `1 ≤ n`, `p₁ ≤ n`, `p₂ ≤ n`, and `n ≤ p₁ + p₂` under standard Lean axioms.

## Main declarations

- `EuclideanSpace.Grassmannian.probMeasure_self_eq_dirac`
- `EuclideanSpace.Grassmannian.lintegral_inter_blaschke_petkantschin`

## References

* Emil Dare, Markus Kiderlen, Christoph Thäle, *A Blaschke–Petkantschin formula for linear and
  affine subspaces with application to intersection probabilities*, arXiv:2404.14253 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Module Topology MeasureTheory Set Metric
open scoped InnerProductSpace ENNReal Matrix Pointwise ProbabilityTheory

namespace EuclideanSpace

/-! ### 1. Linear Intersection Blaschke–Petkantschin Formula (Schneider–Weil Theorem 7.2.5) -/

namespace Grassmannian

section LinearIntersectionBP

/-- At top dimension `n`, `probMeasure n n le_rfl` is the Dirac mass at `stdCoord n n le_rfl`. -/
theorem probMeasure_self_eq_dirac (n : ℕ) :
    probMeasure n n le_rfl = Measure.dirac (stdCoord n n le_rfl) := by
  ext s hs
  let _ : Subsingleton (Grassmannian n n) := subsingleton_self n
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨L, hL⟩
  · simp
  · have huniv : s = Set.univ := Set.eq_univ_of_forall fun M ↦ Subsingleton.elim M L ▸ hL
    subst huniv
    simp [Measure.dirac_apply' _ MeasurableSet.univ]

private def castDim {n q₁ q₂ : ℕ} (h : q₁ = q₂) : Grassmannian n q₁ ≃ₜ Grassmannian n q₂ where
  toFun L := ⟨L.toSubmodule, h ▸ L.finrank_eq⟩
  invFun L := ⟨L.toSubmodule, h.symm ▸ L.finrank_eq⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_starProjection n q₁))
  continuous_invFun :=
    continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_starProjection n q₂))

private lemma measurePreserving_castDim {n q₁ q₂ : ℕ} (h : q₁ = q₂) (hq₁ : q₁ ≤ n)
    (hq₂ : q₂ ≤ n) :
    MeasurePreserving (castDim h) (probMeasure n q₁ hq₁) (probMeasure n q₂ hq₂) := by
  subst h; exact MeasurePreserving.id (probMeasure n q₁ hq₁)

private lemma bpInterConst_eq_one_of_eq_left {n p₂ : ℕ} (_hp₂ : p₂ ≤ n) :
    bpInterConst n n (n + p₂ - n) = 1 := by
  have hsub : n + p₂ - n = p₂ := by omega
  rw [hsub, bpInterConst_def, Nat.sub_self, bpSphereConst_zero, bpSphereConst_self,
    bpSphereConst_zero, mul_one, one_mul,
    mul_one_div_cancel (bpSphereConst_ne_zero n (n - p₂))]

private lemma bpInterConst_eq_one_of_eq_right {n p₁ : ℕ} (_hp₁ : p₁ ≤ n) :
    bpInterConst n p₁ (p₁ + n - n) = 1 := by
  have hsub : p₁ + n - n = p₁ := by omega
  rw [hsub, bpInterConst_def, Nat.sub_self, bpSphereConst_zero, bpSphereConst_self,
    bpSphereConst_zero, mul_one, mul_one,
    mul_one_div_cancel (bpSphereConst_ne_zero n (n - p₁))]

@[instance_reducible]
private def unique_containing_top {n γ : ℕ} (_hγ : γ ≤ n) (L : Grassmannian n γ) :
    Unique (Containing L.toSubmodule n) :=
  let _ : Subsingleton (Grassmannian n n) := subsingleton_self n
  ⟨⟨⟨stdCoord n n le_rfl, fun x _ ↦ by
    have htop : (stdCoord n n le_rfl).toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [(stdCoord n n le_rfl).finrank_eq,
        finrank_euclideanSpace_fin])
    rw [htop]; exact Submodule.mem_top⟩⟩, fun A ↦ Subtype.ext (Subsingleton.elim A.val _)⟩

@[instance_reducible]
private def unique_containing_self {n p : ℕ} (L : Grassmannian n p) :
    Unique (Containing L.toSubmodule p) :=
  ⟨⟨⟨L, le_rfl⟩⟩, fun A ↦ Subtype.ext (Grassmannian.ext
    (Submodule.eq_of_le_of_finrank_eq A.property (by rw [A.val.finrank_eq, L.finrank_eq])).symm)⟩

private lemma lintegral_inter_bp_lt {n p₁ p₂ : ℕ} (hn : 1 ≤ n) (hp₁ : p₁ ≤ n) (hp₂ : p₂ ≤ n)
    (hp : n ≤ p₁ + p₂) (h1 : p₁ < n) (h2 : p₂ < n)
    {F : Grassmannian n p₁ × Grassmannian n p₂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ A : Grassmannian n p₁, ∫⁻ B : Grassmannian n p₂, F (A, B)
        ∂probMeasure n p₂ hp₂ ∂probMeasure n p₁ hp₁ =
      ENNReal.ofReal (bpInterConst n p₁ (p₁ + p₂ - n)) *
        ∫⁻ L : Grassmannian n (p₁ + p₂ - n),
          ∫⁻ A : Containing L.toSubmodule p₁,
            (∫⁻ B : Containing L.toSubmodule p₂,
              F (A.val, B.val) *
                ENNReal.ofReal (subspaceDet A.val.toSubmodule B.val.toSubmodule ^ (p₁ + p₂ - n))
              ∂containingProbMeasure L.toSubmodule p₂
                (by rw [L.finrank_eq]; omega) hp₂)
            ∂containingProbMeasure L.toSubmodule p₁
              (by rw [L.finrank_eq]; omega) hp₁
          ∂probMeasure n (p₁ + p₂ - n) (by omega) := by
  let a := n - p₁
  let b := n - p₂
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hab : a + b ≤ n := by omega
  let F' : Grassmannian n a × Grassmannian n b → ℝ≥0∞ :=
    fun p ↦ F ((orthComplEquiv hp₁).symm p.1, (orthComplEquiv hp₂).symm p.2)
  have hF' : Measurable F' :=
    hF.comp (((orthComplEquiv hp₁).symm.continuous.measurable.comp measurable_fst).prodMk
      ((orthComplEquiv hp₂).symm.continuous.measurable.comp measurable_snd))
  have hLHS :
      (∫⁻ A : Grassmannian n p₁, ∫⁻ B : Grassmannian n p₂, F (A, B)
        ∂probMeasure n p₂ hp₂ ∂probMeasure n p₁ hp₁) =
      ∫⁻ A' : Grassmannian n a, ∫⁻ B' : Grassmannian n b, F' (A', B')
        ∂probMeasure n b (Nat.sub_le n p₂) ∂probMeasure n a (Nat.sub_le n p₁) := by
    rw [← (measurePreserving_orthComplEquiv hp₁).map_eq,
      lintegral_map (f := fun A' : Grassmannian n a ↦
        ∫⁻ B' : Grassmannian n b, F' (A', B') ∂probMeasure n b (Nat.sub_le n p₂))
        hF'.lintegral_prod_right' (orthComplEquiv hp₁).continuous.measurable]
    refine lintegral_congr fun A ↦ ?_
    rw [← (measurePreserving_orthComplEquiv hp₂).map_eq,
      lintegral_map (f := fun B' : Grassmannian n b ↦ F' (orthComplEquiv hp₁ A, B'))
        (hF'.comp (measurable_const.prodMk measurable_id))
        (orthComplEquiv hp₂).continuous.measurable]
    refine lintegral_congr fun B ↦ ?_
    simp [F', Homeomorph.symm_apply_apply]
  rw [hLHS, lintegral_span_blaschke_petkantschin hn ha1 hb1 hab hF']
  have hconst_eq :
      bpSphereConst n (a + b) * bpSphereConst (a + b) a * bpSphereConst (a + b) b /
        (bpSphereConst n a * bpSphereConst n b) = bpInterConst n p₁ (p₁ + p₂ - n) := by
    rw [bpInterConst_def, show n - (p₁ + p₂ - n) = a + b by omega,
      show p₁ - (p₁ + p₂ - n) = b by omega]
    dsimp only [a]; ring
  rw [hconst_eq]
  congr 1
  have hdim_K : n - (p₁ + p₂ - n) = a + b := by omega
  let eK : Grassmannian n (p₁ + p₂ - n) ≃ₜ Grassmannian n (a + b) :=
    (orthComplEquiv (by omega : p₁ + p₂ - n ≤ n)).trans (castDim hdim_K)
  have hmpK : MeasurePreserving eK
      (probMeasure n (p₁ + p₂ - n) (by omega)) (probMeasure n (a + b) hab) :=
    (measurePreserving_castDim hdim_K (Nat.sub_le n _) hab).comp
      (measurePreserving_orthComplEquiv (by omega))
  have hm_K : Measurable fun K : Grassmannian n (a + b) ↦
      ∫⁻ A' : ContainedIn K.toSubmodule a,
        (∫⁻ B' : ContainedIn K.toSubmodule b,
          F' (A'.val, B'.val) * ENNReal.ofReal (subspaceDet A'.val.toSubmodule B'.val.toSubmodule ^
            (n - (a + b)))
          ∂containedInProbMeasure K.toSubmodule b
            ((Nat.le_add_left b a).trans_eq K.finrank_eq.symm))
        ∂containedInProbMeasure K.toSubmodule a
          ((Nat.le_add_right a b).trans_eq K.finrank_eq.symm) :=
    measurable_lintegral_containedIn_pair (Nat.le_add_right a b) (Nat.le_add_left b a) hab
      (hF'.mul (((measurable_subspaceDet_grassmannian n a b).pow_const _).ennreal_ofReal))
  rw [← hmpK.map_eq, lintegral_map hm_K hmpK.measurable]
  refine lintegral_congr fun L ↦ ?_
  have hL_sub : (eK L).toSubmodule = L.toSubmoduleᗮ := rfl
  have hcongr_sub : ∀ (M : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hM : M = L.toSubmoduleᗮ)
      (haM : a ≤ Module.finrank ℝ M) (hbM : b ≤ Module.finrank ℝ M),
      (∫⁻ A' : ContainedIn M a,
        (∫⁻ B' : ContainedIn M b,
          F' (A'.val, B'.val) * ENNReal.ofReal (subspaceDet A'.val.toSubmodule B'.val.toSubmodule ^
            (n - (a + b)))
          ∂containedInProbMeasure M b hbM)
        ∂containedInProbMeasure M a haM) =
      ∫⁻ A' : ContainedIn L.toSubmoduleᗮ a,
        (∫⁻ B' : ContainedIn L.toSubmoduleᗮ b,
          F' (A'.val, B'.val) * ENNReal.ofReal (subspaceDet A'.val.toSubmodule B'.val.toSubmodule ^
            (n - (a + b)))
          ∂containedInProbMeasure L.toSubmoduleᗮ b
            (by have h := Submodule.finrank_add_finrank_orthogonal L.toSubmodule
                rw [finrank_euclideanSpace_fin, L.finrank_eq] at h; omega))
        ∂containedInProbMeasure L.toSubmoduleᗮ a
          (by have h := Submodule.finrank_add_finrank_orthogonal L.toSubmodule
              rw [finrank_euclideanSpace_fin, L.finrank_eq] at h; omega) := by
    rintro _ rfl _ _; rfl
  rw [hcongr_sub _ hL_sub _ _]
  have haL : a ≤ Module.finrank ℝ L.toSubmoduleᗮ := by
    have h := Submodule.finrank_add_finrank_orthogonal L.toSubmodule
    rw [finrank_euclideanSpace_fin, L.finrank_eq] at h; omega
  have hbL : b ≤ Module.finrank ℝ L.toSubmoduleᗮ := by
    have h := Submodule.finrank_add_finrank_orthogonal L.toSubmodule
    rw [finrank_euclideanSpace_fin, L.finrank_eq] at h; omega
  have hmpA := measurePreserving_orthComplContainingEquiv L.toSubmodule
    (by rw [L.finrank_eq]; omega) hp₁ haL
  have hmpB := measurePreserving_orthComplContainingEquiv L.toSubmodule
    (by rw [L.finrank_eq]; omega) hp₂ hbL
  have hm_A : Measurable fun A' : ContainedIn L.toSubmoduleᗮ a ↦
      ∫⁻ B' : ContainedIn L.toSubmoduleᗮ b,
        F' (A'.val, B'.val) * ENNReal.ofReal (subspaceDet A'.val.toSubmodule B'.val.toSubmodule ^
          (n - (a + b)))
        ∂containedInProbMeasure L.toSubmoduleᗮ b hbL :=
    ((hF'.comp (measurable_subtypeVal.prodMap measurable_subtypeVal)).mul
      (((measurable_subspaceDet_grassmannian n a b).comp
        (measurable_subtypeVal.prodMap measurable_subtypeVal)).pow_const
          _).ennreal_ofReal).lintegral_prod_right'
  rw [← hmpA.map_eq, lintegral_map hm_A hmpA.measurable]
  refine lintegral_congr fun A ↦ ?_
  have hm_B : Measurable fun B' : ContainedIn L.toSubmoduleᗮ b ↦
      F' ((orthComplContainingEquiv L.toSubmodule hp₁ A).val, B'.val) *
        ENNReal.ofReal (subspaceDet (orthComplContainingEquiv L.toSubmodule hp₁ A).val.toSubmodule
          B'.val.toSubmodule ^ (n - (a + b))) :=
    ((hF'.comp (measurable_const.prodMk measurable_subtypeVal)).mul
      (((measurable_subspaceDet_grassmannian n a b).comp
        (measurable_const.prodMk measurable_subtypeVal)).pow_const _).ennreal_ofReal)
  rw [← hmpB.map_eq, lintegral_map hm_B hmpB.measurable]
  refine lintegral_congr fun B ↦ ?_
  have hF_eq : F' ((orthComplContainingEquiv L.toSubmodule hp₁ A).val,
      (orthComplContainingEquiv L.toSubmodule hp₂ B).val) = F (A.val, B.val) := by
    dsimp only [F']
    rw [coe_orthComplContainingEquiv, coe_orthComplContainingEquiv,
      Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  have hdet_eq :
      subspaceDet (orthComplContainingEquiv L.toSubmodule hp₁ A).val.toSubmodule
        (orthComplContainingEquiv L.toSubmodule hp₂ B).val.toSubmodule =
      subspaceDet A.val.toSubmodule B.val.toSubmodule := by
    rw [coe_orthComplContainingEquiv, coe_orthComplContainingEquiv,
      toSubmodule_orthComplEquiv, toSubmodule_orthComplEquiv, subspaceDet_orthogonal]
  rw [hF_eq, hdet_eq, show n - (a + b) = p₁ + p₂ - n by omega]

/-- **Linear Intersection Blaschke–Petkantschin Formula** (Schneider–Weil 2008, Theorem 7.2.5):
for `1 ≤ n`, `p₁ ≤ n`, `p₂ ≤ n`, `n ≤ p₁ + p₂`, and Borel measurable
`F : Grassmannian n p₁ × Grassmannian n p₂ → ℝ≥0∞`, disintegration of the product Haar measure
along the intersection `L ∈ Grassmannian n (p₁ + p₂ - n)`. -/
theorem lintegral_inter_blaschke_petkantschin {n p₁ p₂ : ℕ} (hn : 1 ≤ n) (hp₁ : p₁ ≤ n)
    (hp₂ : p₂ ≤ n) (hp : n ≤ p₁ + p₂) {F : Grassmannian n p₁ × Grassmannian n p₂ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ A : Grassmannian n p₁, ∫⁻ B : Grassmannian n p₂, F (A, B)
        ∂probMeasure n p₂ hp₂ ∂probMeasure n p₁ hp₁ =
      ENNReal.ofReal (bpInterConst n p₁ (p₁ + p₂ - n)) *
        ∫⁻ L : Grassmannian n (p₁ + p₂ - n),
          ∫⁻ A : Containing L.toSubmodule p₁,
            (∫⁻ B : Containing L.toSubmodule p₂,
              F (A.val, B.val) *
                ENNReal.ofReal (subspaceDet A.val.toSubmodule B.val.toSubmodule ^ (p₁ + p₂ - n))
              ∂containingProbMeasure L.toSubmodule p₂
                (by rw [L.finrank_eq]; omega) hp₂)
            ∂containingProbMeasure L.toSubmodule p₁
              (by rw [L.finrank_eq]; omega) hp₁
          ∂probMeasure n (p₁ + p₂ - n) (by omega) := by
  rcases eq_or_lt_of_le hp₁ with hp₁_eq | h1
  · obtain rfl : n = p₁ := hp₁_eq.symm
    rw [bpInterConst_eq_one_of_eq_left hp₂, ENNReal.ofReal_one, one_mul,
      probMeasure_self_eq_dirac n,
      lintegral_dirac (stdCoord n n le_rfl) (fun A ↦ ∫⁻ B, F (A, B) ∂probMeasure n p₂ hp₂)]
    have hsub : n + p₂ - n = p₂ := by omega
    let eL : Grassmannian n p₂ ≃ₜ Grassmannian n (n + p₂ - n) := castDim hsub.symm
    have hmpL : MeasurePreserving eL
        (probMeasure n p₂ hp₂) (probMeasure n (n + p₂ - n) (by omega)) :=
      measurePreserving_castDim hsub.symm hp₂ (by omega)
    have hm_rhs : Measurable fun L : Grassmannian n (n + p₂ - n) ↦
        ∫⁻ A : Containing L.toSubmodule n,
          (∫⁻ B : Containing L.toSubmodule p₂,
            F (A.val, B.val) *
              ENNReal.ofReal (subspaceDet A.val.toSubmodule B.val.toSubmodule ^ (n + p₂ - n))
            ∂containingProbMeasure L.toSubmodule p₂
              (by rw [L.finrank_eq]; omega) hp₂)
          ∂containingProbMeasure L.toSubmodule n
            (by rw [L.finrank_eq]; omega) le_rfl := by
      have heq : (fun L : Grassmannian n (n + p₂ - n) ↦
          ∫⁻ A : Containing L.toSubmodule n,
            (∫⁻ B : Containing L.toSubmodule p₂,
              F (A.val, B.val) *
                ENNReal.ofReal (subspaceDet A.val.toSubmodule B.val.toSubmodule ^ (n + p₂ - n))
              ∂containingProbMeasure L.toSubmodule p₂
                (by rw [L.finrank_eq]; omega) hp₂)
            ∂containingProbMeasure L.toSubmodule n
              (by rw [L.finrank_eq]; omega) le_rfl) =
          fun L ↦ F (stdCoord n n le_rfl, eL.symm L) := funext fun L ↦ by
        let _ : Unique (Containing L.toSubmodule n) := unique_containing_top (by omega) L
        rw [lintegral_unique]
        simp only [measure_univ, mul_one]
        have hA : (default : Containing L.toSubmodule n).val = stdCoord n n le_rfl :=
          (subsingleton_self n).elim _ _
        let L' : Grassmannian n p₂ := eL.symm L
        have hL'_sub : L'.toSubmodule = L.toSubmodule := rfl
        have hcongr : ∀ (M : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hM : M = L'.toSubmodule)
            (hpM : Module.finrank ℝ M ≤ p₂),
            (∫⁻ B : Containing M p₂,
              F ((default : Containing L.toSubmodule n).val, B.val) *
                ENNReal.ofReal (subspaceDet (default : Containing L.toSubmodule n).val.toSubmodule
                  B.val.toSubmodule ^ (n + p₂ - n))
              ∂containingProbMeasure M p₂ hpM hp₂) =
            ∫⁻ B : Containing L'.toSubmodule p₂,
              F ((default : Containing L.toSubmodule n).val, B.val) *
                ENNReal.ofReal (subspaceDet (default : Containing L.toSubmodule n).val.toSubmodule
                  B.val.toSubmodule ^ (n + p₂ - n))
              ∂containingProbMeasure L'.toSubmodule p₂ L'.finrank_eq.le hp₂ := by
          rintro _ rfl _; rfl
        rw [hcongr _ hL'_sub.symm _]
        let _ : Unique (Containing L'.toSubmodule p₂) := unique_containing_self L'
        rw [lintegral_unique]
        simp only [measure_univ, mul_one]
        have hB : (default : Containing L'.toSubmodule p₂).val = L' := rfl
        have htop : (stdCoord n n le_rfl).toSubmodule = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [(stdCoord n n le_rfl).finrank_eq,
            finrank_euclideanSpace_fin])
        rw [hA, hB, htop, subspaceDet_top_left, one_pow, ENNReal.ofReal_one, mul_one]
      rw [heq]; exact hF.comp (measurable_const.prodMk eL.symm.continuous.measurable)
    rw [← hmpL.map_eq, lintegral_map hm_rhs hmpL.measurable]
    refine lintegral_congr fun L ↦ ?_
    let _ : Unique (Containing (eL L).toSubmodule n) := unique_containing_top (by omega) (eL L)
    rw [lintegral_unique]; simp only [measure_univ, mul_one]
    have hA : (default : Containing (eL L).toSubmodule n).val = stdCoord n n le_rfl :=
      (subsingleton_self n).elim _ _
    have hL_sub : (eL L).toSubmodule = L.toSubmodule := rfl
    have hcongr : ∀ (M : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hM : M = L.toSubmodule)
        (hpM : Module.finrank ℝ M ≤ p₂),
        (∫⁻ B : Containing M p₂,
          F ((default : Containing (eL L).toSubmodule n).val, B.val) *
            ENNReal.ofReal (subspaceDet (default : Containing (eL L).toSubmodule n).val.toSubmodule
              B.val.toSubmodule ^ (n + p₂ - n))
          ∂containingProbMeasure M p₂ hpM hp₂) =
        ∫⁻ B : Containing L.toSubmodule p₂,
          F ((default : Containing (eL L).toSubmodule n).val, B.val) *
            ENNReal.ofReal (subspaceDet (default : Containing (eL L).toSubmodule n).val.toSubmodule
              B.val.toSubmodule ^ (n + p₂ - n))
          ∂containingProbMeasure L.toSubmodule p₂ L.finrank_eq.le hp₂ := by
      rintro _ rfl _; rfl
    rw [hcongr _ hL_sub _]
    let _ : Unique (Containing L.toSubmodule p₂) := unique_containing_self L
    rw [lintegral_unique]; simp only [measure_univ, mul_one]
    have hB : (default : Containing L.toSubmodule p₂).val = L := rfl
    have htop : (stdCoord n n le_rfl).toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [(stdCoord n n le_rfl).finrank_eq,
        finrank_euclideanSpace_fin])
    rw [hA, hB, htop, subspaceDet_top_left, one_pow, ENNReal.ofReal_one, mul_one]
  rcases eq_or_lt_of_le hp₂ with hp₂_eq | h2
  · obtain rfl : n = p₂ := hp₂_eq.symm
    rw [bpInterConst_eq_one_of_eq_right hp₁, ENNReal.ofReal_one, one_mul]
    have hLHS : (∫⁻ A : Grassmannian n p₁, ∫⁻ B : Grassmannian n n, F (A, B)
        ∂probMeasure n n le_rfl ∂probMeasure n p₁ hp₁) =
        ∫⁻ A : Grassmannian n p₁, F (A, stdCoord n n le_rfl) ∂probMeasure n p₁ hp₁ := by
      refine lintegral_congr fun A ↦ ?_
      rw [probMeasure_self_eq_dirac n,
        lintegral_dirac (stdCoord n n le_rfl) (fun B ↦ F (A, B))]
    rw [hLHS]
    have hsub : p₁ + n - n = p₁ := by omega
    let eL : Grassmannian n p₁ ≃ₜ Grassmannian n (p₁ + n - n) := castDim hsub.symm
    have hmpL : MeasurePreserving eL
        (probMeasure n p₁ hp₁) (probMeasure n (p₁ + n - n) (by omega)) :=
      measurePreserving_castDim hsub.symm hp₁ (by omega)
    have hm_rhs : Measurable fun L : Grassmannian n (p₁ + n - n) ↦
        ∫⁻ A : Containing L.toSubmodule p₁,
          (∫⁻ B : Containing L.toSubmodule n,
            F (A.val, B.val) *
              ENNReal.ofReal (subspaceDet A.val.toSubmodule B.val.toSubmodule ^ (p₁ + n - n))
            ∂containingProbMeasure L.toSubmodule n
              (by rw [L.finrank_eq]; omega) le_rfl)
          ∂containingProbMeasure L.toSubmodule p₁
            (by rw [L.finrank_eq]; omega) hp₁ := by
      have heq : (fun L : Grassmannian n (p₁ + n - n) ↦
          ∫⁻ A : Containing L.toSubmodule p₁,
            (∫⁻ B : Containing L.toSubmodule n,
              F (A.val, B.val) *
                ENNReal.ofReal (subspaceDet A.val.toSubmodule B.val.toSubmodule ^ (p₁ + n - n))
              ∂containingProbMeasure L.toSubmodule n
                (by rw [L.finrank_eq]; omega) le_rfl)
            ∂containingProbMeasure L.toSubmodule p₁
              (by rw [L.finrank_eq]; omega) hp₁) =
          fun L ↦ F (eL.symm L, stdCoord n n le_rfl) := funext fun L ↦ by
        let L' : Grassmannian n p₁ := eL.symm L
        have hL'_sub : L'.toSubmodule = L.toSubmodule := rfl
        have hcongr : ∀ (M : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hM : M = L'.toSubmodule)
            (hpM : Module.finrank ℝ M ≤ p₁) (hnM : Module.finrank ℝ M ≤ n),
            (∫⁻ A : Containing M p₁,
              (∫⁻ B : Containing M n,
                F (A.val, B.val) *
                  ENNReal.ofReal (subspaceDet A.val.toSubmodule B.val.toSubmodule ^ (p₁ + n - n))
                ∂containingProbMeasure M n hnM le_rfl)
              ∂containingProbMeasure M p₁ hpM hp₁) =
            ∫⁻ A : Containing L'.toSubmodule p₁,
              (∫⁻ B : Containing L'.toSubmodule n,
                F (A.val, B.val) *
                  ENNReal.ofReal (subspaceDet A.val.toSubmodule B.val.toSubmodule ^ (p₁ + n - n))
                ∂containingProbMeasure L'.toSubmodule n (L'.finrank_eq.trans_le hp₁) le_rfl)
              ∂containingProbMeasure L'.toSubmodule p₁ L'.finrank_eq.le hp₁ := by
          rintro _ rfl _ _; rfl
        rw [hcongr _ hL'_sub.symm _ _]
        let _ : Unique (Containing L'.toSubmodule p₁) := unique_containing_self L'
        let _ : Unique (Containing L'.toSubmodule n) := unique_containing_top hp₁ L'
        rw [lintegral_unique]; simp only [measure_univ, mul_one]
        rw [lintegral_unique]; simp only [measure_univ, mul_one]
        have hA : (default : Containing L'.toSubmodule p₁).val = L' := rfl
        have hB : (default : Containing L'.toSubmodule n).val = stdCoord n n le_rfl :=
          (subsingleton_self n).elim _ _
        have htop : (stdCoord n n le_rfl).toSubmodule = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [(stdCoord n n le_rfl).finrank_eq,
            finrank_euclideanSpace_fin])
        rw [hA, hB, htop, subspaceDet_top_right, one_pow, ENNReal.ofReal_one, mul_one]
      rw [heq]; exact hF.comp (eL.symm.continuous.measurable.prodMk measurable_const)
    rw [← hmpL.map_eq, lintegral_map hm_rhs hmpL.measurable]
    refine lintegral_congr fun L ↦ ?_
    have hL_sub : (eL L).toSubmodule = L.toSubmodule := rfl
    have hcongr : ∀ (M : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hM : M = L.toSubmodule)
        (hpM : Module.finrank ℝ M ≤ p₁) (hnM : Module.finrank ℝ M ≤ n),
        (∫⁻ A : Containing M p₁,
          (∫⁻ B : Containing M n,
            F (A.val, B.val) *
              ENNReal.ofReal (subspaceDet A.val.toSubmodule B.val.toSubmodule ^ (p₁ + n - n))
            ∂containingProbMeasure M n hnM le_rfl)
          ∂containingProbMeasure M p₁ hpM hp₁) =
        ∫⁻ A : Containing L.toSubmodule p₁,
          (∫⁻ B : Containing L.toSubmodule n,
            F (A.val, B.val) *
              ENNReal.ofReal (subspaceDet A.val.toSubmodule B.val.toSubmodule ^ (p₁ + n - n))
            ∂containingProbMeasure L.toSubmodule n (L.finrank_eq.trans_le hp₁) le_rfl)
          ∂containingProbMeasure L.toSubmodule p₁ L.finrank_eq.le hp₁ := by
      rintro _ rfl _ _; rfl
    rw [hcongr _ hL_sub _ _]
    let _ : Unique (Containing L.toSubmodule p₁) := unique_containing_self L
    let _ : Unique (Containing L.toSubmodule n) := unique_containing_top hp₁ L
    rw [lintegral_unique]; simp only [measure_univ, mul_one]
    rw [lintegral_unique]; simp only [measure_univ, mul_one]
    have hA : (default : Containing L.toSubmodule p₁).val = L := rfl
    have hB : (default : Containing L.toSubmodule n).val = stdCoord n n le_rfl :=
      (subsingleton_self n).elim _ _
    have htop : (stdCoord n n le_rfl).toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [(stdCoord n n le_rfl).finrank_eq,
        finrank_euclideanSpace_fin])
    rw [hA, hB, htop, subspaceDet_top_right, one_pow, ENNReal.ofReal_one, mul_one]
  exact lintegral_inter_bp_lt hn hp₁ hp₂ hp h1 h2 hF

end LinearIntersectionBP

end Grassmannian


end EuclideanSpace

end
