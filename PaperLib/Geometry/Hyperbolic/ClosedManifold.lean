module

public import PaperLib.Geometry.Hyperbolic.ConvexHull
public import PaperLib.GroupTheory.SemidirectProduct.Rank
public import Mathlib.GroupTheory.Commensurable

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Closed Hyperbolic Manifolds, Covering Relations, and Circle Witness

Closed (complete, compact, orientable) hyperbolic $(m + 1)$-manifolds modeled as discrete
torsion-free cocompact holonomy lattices in $\mathrm{SO}^+(m + 1, 1)$ without parabolic elements,
together with their geometric invariants, covering and commensurability relations, and a concrete
dimension-$1$ ($m = 0$) circle witness. (For the dimension-$2$ genus-$2$ surface witness, see
`PaperLib.Geometry.Hyperbolic.SurfaceWitness`.)

## Main declarations

* `TauCeti.HypVec`, `TauCeti.HypSpace`
* `TauCeti.conjSubgroup_one`, `TauCeti.conjSubgroup_mul`, `TauCeti.conjSubgroup_mono`,
  `TauCeti.relIndex_conjSubgroup`
* `TauCeti.ClosedHypManifold`, `TauCeti.ClosedHypManifold.rank`,
  `TauCeti.ClosedHypManifold.IsMargulisNumber`, `TauCeti.ClosedHypManifold.injRadius`,
  `TauCeti.ClosedHypManifold.maxEmbeddedBallRadius`, `TauCeti.ClosedHypManifold.IsIsometricTo`,
  `TauCeti.ClosedHypManifold.isometrySetoid`
* `TauCeti.IsometryClass`, `TauCeti.IsIsometryInvariant`, `TauCeti.IsometryClass.liftProp`
* `TauCeti.IsFiniteSheetedCover`, `TauCeti.IsDoubleCover`, `TauCeti.IsCyclicCover`,
  `TauCeti.IsCommensurable`, `TauCeti.IsCyclicCommensurable`,
  `TauCeti.ClosedHypManifold.exists_conj_commensurable_of_isCommensurable`
* `TauCeti.circleManifold`, `TauCeti.circleManifold_rank`,
  `TauCeti.circleManifold_isMargulisNumber`, `TauCeti.circleManifold_injRadius`
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace Pointwise

open PaperLib.Geometry.Hyperbolic
namespace TauCeti

/-! ### 1. Hyperboloid Carrier Abbreviations and Subgroup Conjugation Lemmas -/

/-- Ambient Euclidean space $\mathbb{R}^m \times \mathbb{R}$ for $\mathbb{H}^{m+1}$. -/
abbrev HypVec (m : ℕ) : Type := WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)

/-- Hyperbolic $(m + 1)$-space $\mathbb{H}^{m+1}$ in the Lorentzian hyperboloid model. -/
abbrev HypSpace (m : ℕ) : Type := HyperboloidSpace (HypVec m)

section LorentzGroupHelpers

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Conjugating a subgroup of $O^+(V)$ by `1` is the identity. -/
@[simp] theorem conjSubgroup_one (Γ : Subgroup (OrthochronousLorentz V)) :
    conjSubgroup 1 Γ = Γ := by
  ext x; simp [mem_conjSubgroup_iff]

/-- Subgroup conjugation in $O^+(V)$ is multiplicative. -/
theorem conjSubgroup_mul (g₁ g₂ : OrthochronousLorentz V)
    (Γ : Subgroup (OrthochronousLorentz V)) :
    conjSubgroup (g₁ * g₂) Γ = conjSubgroup g₁ (conjSubgroup g₂ Γ) := by
  ext x; simp only [mem_conjSubgroup_iff, mul_inv_rev, mul_assoc]

/-- Subgroup conjugation in $O^+(V)$ is monotone with respect to subgroup inclusion. -/
theorem conjSubgroup_mono (g : OrthochronousLorentz V)
    {H K : Subgroup (OrthochronousLorentz V)} (h : H ≤ K) :
    conjSubgroup g H ≤ conjSubgroup g K := fun _ hx ↦
  mem_conjSubgroup_iff.mpr (h (mem_conjSubgroup_iff.mp hx))

/-- Subgroup conjugation in $O^+(V)$ preserves `Subgroup.relIndex`. -/
theorem relIndex_conjSubgroup (g : OrthochronousLorentz V)
    (H K : Subgroup (OrthochronousLorentz V)) :
    (conjSubgroup g H).relIndex (conjSubgroup g K) = H.relIndex K :=
  Subgroup.relIndex_map_map_of_injective H K (MulAut.conj g).injective

end LorentzGroupHelpers

section TranslationLengthZpow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a loxodromic isometry $g \in O^+(\mathbb{H}^n)$ and $k \in \mathbb{Z}$,
$\ell(g^k) = |k| \cdot \ell(g)$. -/
private theorem translationLength_zpow {g : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hg : IsLoxodromic g) (k : ℤ) :
    translationLength (g ^ k) = |(k : ℝ)| * translationLength g := by
  obtain ⟨h, A, hconj⟩ := hg.exists_conj_similarity
  have hpow : ∀ n : ℕ, translationLength (g ^ n) = (n : ℝ) * translationLength g := fun n ↦ by
    rw [← translationLength_conj h (g ^ n), ← conj_pow, hconj, lorentzSimilarity_pow,
      translationLength_lorentzSimilarity, Real.log_pow, Real.log_exp, abs_mul, Nat.abs_cast,
      abs_of_pos hg.2]
  cases k with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast, Nat.abs_cast] using hpow n
  | negSucc n =>
    rw [zpow_negSucc, translationLength_inv, hpow (n + 1)]
    have hcast : ((Int.negSucc n : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by
      simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    rw [hcast, abs_neg, Nat.abs_cast]

end TranslationLengthZpow

/-! ### 2. Closed Hyperbolic $(m + 1)$-Manifolds and Geometric Invariants -/

/-- A closed (complete, compact, orientable) hyperbolic $(m + 1)$-manifold
$M = \Gamma \backslash \mathbb{H}^{m+1}$, represented by its discrete torsion-free cocompact
holonomy lattice $\Gamma \le \mathrm{SO}^+(m + 1, 1)$ without parabolic elements. -/
structure ClosedHypManifold (m : ℕ) where
  /-- The holonomy lattice $\Gamma \le O^+(m + 1, 1)$. -/
  subgroup : Subgroup (OrthochronousLorentz (HypVec m))
  /-- Orientability: $\Gamma \le \mathrm{SO}^+(m + 1, 1)$. -/
  le_special : subgroup ≤ specialOrthochronousLorentzSubgroup (HypVec m)
  /-- Discreteness of $\Gamma$ in $O^+(m + 1, 1)$. -/
  discrete : DiscreteTopology subgroup
  /-- $\Gamma$ is torsion-free. -/
  torsionFree : IsTorsionFree subgroup
  /-- Compactness forbids parabolic elements in $\Gamma$. -/
  noParabolics : ∀ γ ∈ subgroup, ¬ IsParabolic γ
  /-- Finite generation of $\Gamma = \pi_1(M)$. -/
  fg : Group.FG subgroup
  /-- Cocompactness: bounded fundamental domain radius around the basepoint orbit. -/
  cocompact : ∃ R : ℝ, 0 ≤ R ∧ ∀ x : HypSpace m,
    ∃ γ ∈ subgroup, dist x (γ • (HyperboloidSpace.origin : HypSpace m)) ≤ R

namespace ClosedHypManifold

variable {m : ℕ}

/-- Every closed hyperbolic manifold has discrete holonomy subgroup. -/
instance instDiscreteTopology (M : ClosedHypManifold m) : DiscreteTopology M.subgroup := M.discrete

/-- Every closed hyperbolic manifold has finitely generated holonomy subgroup. -/
instance instGroupFG (M : ClosedHypManifold m) : Group.FG M.subgroup := M.fg

/-- Every nontrivial element of the holonomy lattice of a closed hyperbolic manifold is loxodromic.
-/
theorem isLoxodromic_of_ne_one {M : ClosedHypManifold m}
    {γ : OrthochronousLorentz (HypVec m)} (hγ : γ ∈ M.subgroup) (hne : γ ≠ 1) :
    IsLoxodromic γ :=
  (M.torsionFree.isParabolic_or_isLoxodromic hγ hne).resolve_left (M.noParabolics γ hγ)

/-- The holonomy lattice of a closed hyperbolic manifold is nontrivial. -/
theorem exists_ne_one (M : ClosedHypManifold m) : ∃ γ ∈ M.subgroup, γ ≠ 1 := by
  obtain ⟨R, _, hcov⟩ := M.cocompact
  let o : HypSpace m := HyperboloidSpace.origin
  let x : HypSpace m := lorentzBoost (E := EuclideanSpace ℝ (Fin m)) (R + 1) • o
  obtain ⟨γ, hγ, hdx⟩ := hcov x
  refine ⟨γ, hγ, ?_⟩
  rintro rfl; rw [one_smul] at hdx
  have hdist : dist x o = R + 1 := by
    refine Real.cosh_injOn (Set.mem_Ici.mpr dist_nonneg) (Set.mem_Ici.mpr (by linarith)) ?_
    rw [dist_comm, HyperboloidSpace.cosh_dist, HyperboloidSpace.val_origin,
      HyperboloidSpace.toHyperboloid_smul, OrthochronousLorentz.coe_smul_hyperboloid,
      HyperboloidSpace.val_origin, lorentzBoost_apply_base, lorentzForm_apply]; simp
  linarith [show dist x o ≤ R from hdx]

private lemma cosh_dist_upperHalfSpace_axis_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e₀ : E} (he₀ : ‖e₀‖ = 1) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 < t) :
    Real.sqrt (R ^ 2 + 1) ≤
      Real.cosh (Hyperboloid.hyperboloidDist
        (cayleyToHyperboloid
          (UpperHalfSpace.mk (WithLp.toLp 2 (R • e₀, (1 : ℝ))) (by simp)))
        (cayleyToHyperboloid
          (UpperHalfSpace.mk (WithLp.toLp 2 ((0 : E), t)) (by simpa using ht)))) := by
  let p₁ : UpperHalfSpace E := UpperHalfSpace.mk (WithLp.toLp 2 (R • e₀, (1 : ℝ))) (by simp)
  let p₂ : UpperHalfSpace E := UpperHalfSpace.mk (WithLp.toLp 2 ((0 : E), t)) (by simpa using ht)
  have hsub := cosh_hyperboloidDist_cayley_sub_one p₁ p₂
  rw [show (p₁ : WithLp 2 (E × ℝ)) = WithLp.toLp 2 (R • e₀, (1 : ℝ)) from
      UpperHalfSpace.coe_mk _ _,
    show (p₂ : WithLp 2 (E × ℝ)) = WithLp.toLp 2 ((0 : E), t) from UpperHalfSpace.coe_mk _ _,
    show p₁.height = 1 from UpperHalfSpace.height_mk _ _,
    show p₂.height = t from UpperHalfSpace.height_mk _ _] at hsub
  simp only [WithLp.toLp_fst, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR, he₀,
    mul_one] at hsub
  have h2 : (R ^ 2 + (1 - t) ^ 2) / (2 * t) + 1 = (R ^ 2 + 1 + t ^ 2) / (2 * t) := by
    field_simp [ht.ne']; ring
  have hdiv : Real.sqrt (R ^ 2 + 1) ≤ (R ^ 2 + (1 - t) ^ 2) / (2 * t) + 1 := by
    rw [h2, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (t - Real.sqrt (R ^ 2 + 1)), Real.sq_sqrt (by positivity : 0 ≤ R ^ 2 + 1)]
  linarith

/-- In dimension $m + 1 \ge 2$ ($1 \le m$), $\pi_1(M)$ is never cyclic. -/
theorem not_isCyclic_of_one_le (M : ClosedHypManifold m) (hm : 1 ≤ m) : ¬ IsCyclic M.subgroup := by
  intro hcyc
  obtain ⟨γ₀, hγ₀, hγ₀_ne⟩ := M.exists_ne_one
  obtain ⟨⟨g, hg⟩, hgen⟩ := hcyc.exists_generator
  have hg_ne : g ≠ 1 := by
    rintro rfl; obtain ⟨k, hk⟩ := hgen ⟨γ₀, hγ₀⟩
    have h1 : (1 : OrthochronousLorentz (HypVec m)) ^ k = γ₀ := congrArg Subtype.val hk
    rw [one_zpow] at h1; exact hγ₀_ne h1.symm
  obtain ⟨h, A, hconj⟩ := (M.isLoxodromic_of_ne_one hg hg_ne).exists_conj_similarity
  let c : ℝ := Real.exp (translationLength g); have hc : 0 < c := Real.exp_pos _
  let o : HypSpace m := HyperboloidSpace.origin
  let b₀ : HypSpace m := HyperboloidSpace.ofHyperboloid
    (cayleyToHyperboloid (upperHalfSpaceBasePoint (E := EuclideanSpace ℝ (Fin m))))
  obtain ⟨D, hD_nn, hcov⟩ := M.cocompact
  let d₀ : ℝ := dist (h • o) b₀
  let R : ℝ := Real.cosh (D + d₀ + 1); have hR_nn : 0 ≤ R := (Real.cosh_pos _).le
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
  let hpR : HypSpace m := HyperboloidSpace.ofHyperboloid (cayleyToHyperboloid
    (UpperHalfSpace.mk (WithLp.toLp 2 (R • e₀, (1 : ℝ))) (by simp)))
  obtain ⟨γ, hγ, hdx⟩ := hcov (h⁻¹ • hpR)
  obtain ⟨k, hk⟩ := hgen ⟨γ, hγ⟩
  have hgk_conj : h * g ^ k * h⁻¹ = lorentzSimilarity (c ^ k) (zpow_pos hc k) (A ^ k) 0 := by
    rw [← conj_zpow, hconj]
    refine Int.induction_on k
      (by
        simp only [zpow_zero, lorentzSimilarity_one_zero]
        exact OrthochronousLorentz.ext fun _ ↦ rfl)
      (fun j ih ↦ by
        rw [zpow_add, zpow_one, ih, lorentzSimilarity_mul]
        simp only [zpow_add₀ hc.ne', zpow_one, map_zero, smul_zero, add_zero]; congr 1)
      (fun j ih ↦ by
        have hinv : (lorentzSimilarity c hc A 0)⁻¹ =
            lorentzSimilarity c⁻¹ (inv_pos.mpr hc) A⁻¹ 0 := by
          rw [lorentzSimilarity_inv]; simp; rfl
        rw [zpow_sub, zpow_one, ih, hinv, lorentzSimilarity_mul]
        simp only [zpow_sub₀ hc.ne', zpow_one, div_eq_mul_inv, map_zero, smul_zero, add_zero]
        congr 1; rw [zpow_sub, zpow_one]; rfl)
  let qk : UpperHalfSpace (EuclideanSpace ℝ (Fin m)) :=
    UpperHalfSpace.mk (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin m)), c ^ k))
      (by simpa using zpow_pos hc k)
  let hqk : HypSpace m := HyperboloidSpace.ofHyperboloid (cayleyToHyperboloid qk)
  have hqk_eq : (h * g ^ k * h⁻¹) • b₀ = hqk := by
    rw [hgk_conj]; apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
    rw [HyperboloidSpace.toHyperboloid_smul, HyperboloidSpace.toHyperboloid_ofHyperboloid,
      HyperboloidSpace.toHyperboloid_ofHyperboloid, ← cayleyToHyperboloid_similarity]
    congr 2; exact UpperHalfSpace.ext_fst_height (by simp [qk]) (by simp [qk])
  have hdist_le : dist hpR hqk ≤ D + d₀ := by
    rw [← hqk_eq]
    have h1 : dist hpR ((h * g ^ k * h⁻¹) • (h • o)) = dist (h⁻¹ • hpR) (γ • o) := by
      rw [← dist_smul h⁻¹]
      simp only [mul_smul, inv_smul_smul, show g ^ k = γ from congrArg Subtype.val hk]
    linarith [dist_triangle hpR ((h * g ^ k * h⁻¹) • (h • o)) ((h * g ^ k * h⁻¹) • b₀),
      dist_smul (h * g ^ k * h⁻¹) (h • o) b₀]
  have hcosh_ge : Real.sqrt (R ^ 2 + 1) ≤ Real.cosh (dist hpR hqk) :=
    cosh_dist_upperHalfSpace_axis_ge (by simp [e₀]) hR_nn (zpow_pos hc k)
  have hcosh_le : Real.cosh (dist hpR hqk) ≤ Real.cosh (D + d₀) :=
    Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (by positivity : 0 ≤ D + d₀)]; exact hdist_le)
  have h1 : Real.cosh (D + d₀) < R := Real.cosh_lt_cosh.mpr (by
    rw [abs_of_nonneg (by positivity : 0 ≤ D + d₀),
      abs_of_nonneg (by positivity : 0 ≤ D + d₀ + 1)]; linarith)
  have h2 : R < Real.sqrt (R ^ 2 + 1) :=
    (Real.sqrt_sq hR_nn).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg R) (by linarith))
  linarith

/-- The rank $\mathrm{rank}(M) = \mathrm{rank}(\pi_1(M))$ of a closed hyperbolic manifold. -/
noncomputable def rank (M : ClosedHypManifold m) : ℕ := Group.rank M.subgroup

theorem rank_def (M : ClosedHypManifold m) : M.rank = Group.rank M.subgroup := rfl

/-- Every closed hyperbolic manifold has rank at least `1`. -/
theorem one_le_rank (M : ClosedHypManifold m) : 1 ≤ M.rank := by
  obtain ⟨γ, hγ, hne⟩ := M.exists_ne_one
  have : Nontrivial M.subgroup := ⟨⟨⟨γ, hγ⟩, 1, fun h ↦ hne (congrArg Subtype.val h)⟩⟩
  exact Group.rank_pos M.subgroup

/-- Every closed hyperbolic $(m + 1)$-manifold with $1 \le m$ has rank at least `2`. -/
theorem two_le_rank_of_one_le (M : ClosedHypManifold m) (hm : 1 ≤ m) : 2 ≤ M.rank := by
  by_contra hlt
  exact M.not_isCyclic_of_one_le hm (Group.rank_le_one_iff_isCyclic.mp (by rw [← rank_def]; omega))

/-- A positive real number $\delta$ is a Margulis number for $M$ if for every
$x \in \mathbb{H}^{m+1}$, $\langle \{\gamma \in \Gamma \mid d(x, \gamma \cdot x) \le \delta\}
\rangle$ is cyclic. -/
def IsMargulisNumber (M : ClosedHypManifold m) (δ : ℝ) : Prop :=
  Metric.IsMargulisNumber (X := HypSpace m) M.subgroup δ

theorem isMargulisNumber_def (M : ClosedHypManifold m) (δ : ℝ) :
    M.IsMargulisNumber δ = Metric.IsMargulisNumber (X := HypSpace m) M.subgroup δ := rfl

@[simp, grind =] theorem isMargulisNumber_iff {M : ClosedHypManifold m} {δ : ℝ} :
    M.IsMargulisNumber δ ↔ 0 < δ ∧ ∀ x : HypSpace m,
      IsCyclic (Subgroup.closure {γ ∈ M.subgroup | dist x (γ • x) ≤ δ}) := Iff.rfl

/-- Every Margulis number of a closed hyperbolic manifold is strictly positive. -/
theorem IsMargulisNumber.pos {M : ClosedHypManifold m} {δ : ℝ} (h : M.IsMargulisNumber δ) :
    0 < δ := h.1

/-- Antitonicity of `ClosedHypManifold.IsMargulisNumber` in $\delta > 0$. -/
theorem IsMargulisNumber.anti {M : ClosedHypManifold m} {δ₁ δ₂ : ℝ} (hpos : 0 < δ₁)
    (hle : δ₁ ≤ δ₂) (h : M.IsMargulisNumber δ₂) : M.IsMargulisNumber δ₁ :=
  Metric.IsMargulisNumber.anti hpos hle h

/-- Every positive $\varepsilon$ strictly below `TauCeti.margulisConstant` is a Margulis number. -/
theorem isMargulisNumber_of_lt_margulisConstant (M : ClosedHypManifold m) {ε : ℝ}
    (hε : 0 < ε) (hε_lt : ε < margulisConstant (EuclideanSpace ℝ (Fin m))) :
    M.IsMargulisNumber ε := by
  refine ⟨hε, fun x ↦ ?_⟩
  let S : Set (OrthochronousLorentz (HypVec m)) := {γ ∈ M.subgroup | dist x (γ • x) ≤ ε}
  by_cases hex : ∃ α ∈ S, α ≠ 1
  · obtain ⟨α, ⟨hαM, hdα⟩, hα_ne⟩ := hex
    obtain ⟨ξ₁, ξ₂, hne12, _, _, hα_only⟩ :=
      (M.isLoxodromic_of_ne_one hαM hα_ne).exists_two_fixed_sphere
    have hle : Subgroup.closure S ≤ loxAxisStab M.subgroup ξ₁ ξ₂ := by
      rw [Subgroup.closure_le]; intro β ⟨hβM, hdβ⟩
      by_cases hβ_ne : β = 1
      · subst hβ_ne; exact (loxAxisStab M.subgroup ξ₁ ξ₂).one_mem
      · rcases margulis_lemma M.torsionFree x.toHyperboloid hαM hα_ne hβM hβ_ne
            (lt_of_le_of_lt hdα hε_lt) (lt_of_le_of_lt hdβ hε_lt) with
          ⟨hα_para, _⟩ | ⟨_, _, η₁, η₂, hηne, hαη1, hαη2, hβη1, hβη2⟩
        · exact (M.noParabolics α hαM hα_para).elim
        · rcases hα_only η₁ hαη1 with h1 | h1 <;> rcases hα_only η₂ hαη2 with h2 | h2
          · exact (hηne (h1.trans h2.symm)).elim
          · exact ⟨hβM, h1 ▸ hβη1, h2 ▸ hβη2⟩
          · exact ⟨hβM, h2 ▸ hβη2, h1 ▸ hβη1⟩
          · exact (hηne (h1.trans h2.symm)).elim
    exact @Subgroup.isCyclic_of_le _ _ _ (loxAxisStab M.subgroup ξ₁ ξ₂) hle
      (isCyclic_loxAxisStab M.torsionFree hne12)
  · push Not at hex
    have hbot : Subgroup.closure S = ⊥ :=
      le_antisymm ((Subgroup.closure_le _).mpr fun γ hγ ↦ Subgroup.mem_bot.2 (hex γ hγ)) bot_le
    rw [Subgroup.isCyclic_iff_exists_zpowers_eq]
    exact ⟨1, by rw [Subgroup.zpowers_one_eq_bot, hbot]⟩

/-- Injectivity radius $\mathrm{inj}(M)$, half the minimal nontrivial translation length in
$\Gamma$. -/
noncomputable def injRadius (M : ClosedHypManifold m) : ℝ :=
  (1 / 2) * sInf {ℓ : ℝ | ∃ γ ∈ M.subgroup, γ ≠ 1 ∧ ℓ = translationLength γ}

theorem injRadius_def (M : ClosedHypManifold m) : M.injRadius =
    (1 / 2) * sInf {ℓ : ℝ | ∃ γ ∈ M.subgroup, γ ≠ 1 ∧ ℓ = translationLength γ} := rfl

/-- The injectivity radius of a closed hyperbolic manifold is nonnegative. -/
theorem injRadius_nonneg (M : ClosedHypManifold m) : 0 ≤ M.injRadius :=
  mul_nonneg (by norm_num) (Real.sInf_nonneg fun _ ⟨γ, _, _, h⟩ ↦ h ▸ translationLength_nonneg γ)

/-- `M.injRadius` is at most half the translation length of any nontrivial holonomy element. -/
theorem injRadius_le_half_translationLength {M : ClosedHypManifold m}
    {γ : OrthochronousLorentz (HypVec m)} (hγ : γ ∈ M.subgroup) (hne : γ ≠ 1) :
    M.injRadius ≤ (1 / 2) * translationLength γ :=
  mul_le_mul_of_nonneg_left (csInf_le ⟨0, fun _ ⟨g, _, _, h⟩ ↦
    h ▸ translationLength_nonneg g⟩ ⟨γ, hγ, hne, rfl⟩) (by norm_num)

/-- Lower bound criterion for `ClosedHypManifold.injRadius`. -/
theorem le_injRadius_of_forall {M : ClosedHypManifold m} {r : ℝ}
    (hr : ∀ γ ∈ M.subgroup, γ ≠ 1 → 2 * r ≤ translationLength γ) : r ≤ M.injRadius := by
  rw [injRadius_def]; obtain ⟨γ₀, hγ₀, hγ₀_ne⟩ := M.exists_ne_one
  have hle : 2 * r ≤ sInf {ℓ : ℝ | ∃ γ ∈ M.subgroup, γ ≠ 1 ∧ ℓ = translationLength γ} :=
    le_csInf ⟨_, γ₀, hγ₀, hγ₀_ne, rfl⟩ fun _ ⟨γ, hγ, hne, h⟩ ↦ h ▸ hr γ hγ hne
  linarith

/-- Maximal radius of an isometrically embedded open ball in $M = \Gamma \backslash
\mathbb{H}^{m+1}$. -/
noncomputable def maxEmbeddedBallRadius (M : ClosedHypManifold m) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∃ x : HypSpace m, ∀ γ ∈ M.subgroup, γ ≠ 1 → 2 * r ≤ dist x (γ • x)}

theorem maxEmbeddedBallRadius_def (M : ClosedHypManifold m) : M.maxEmbeddedBallRadius =
    sSup {r : ℝ | 0 ≤ r ∧ ∃ x : HypSpace m, ∀ γ ∈ M.subgroup, γ ≠ 1 → 2 * r ≤ dist x (γ • x)} := rfl

private lemma conj_ne_one_of_ne_one {G : Type*} [Group G] {g x : G} (hx : x ≠ 1) :
    g * x * g⁻¹ ≠ 1 := fun h1 ↦ hx (by
  have := congrArg (fun u ↦ g⁻¹ * u * g) h1; simpa [mul_assoc] using this)

private lemma mem_conjSubgroup_of_mem {g x : OrthochronousLorentz (HypVec m)}
    {Γ : Subgroup (OrthochronousLorentz (HypVec m))} (hx : x ∈ Γ) :
    g * x * g⁻¹ ∈ conjSubgroup g Γ :=
  mem_conjSubgroup_iff.mpr (by rw [show g⁻¹ * (g * x * g⁻¹) * g = x by group]; exact hx)

/-- The set of embedded ball radii of a closed hyperbolic manifold is bounded above. -/
theorem bddAbove_embeddedBallRadii (M : ClosedHypManifold m) : BddAbove
    {r : ℝ | 0 ≤ r ∧ ∃ x : HypSpace m, ∀ γ ∈ M.subgroup, γ ≠ 1 → 2 * r ≤ dist x (γ • x)} := by
  obtain ⟨R, _, hcov⟩ := M.cocompact; obtain ⟨γ₀, hγ₀, hγ₀_ne⟩ := M.exists_ne_one
  let o : HypSpace m := HyperboloidSpace.origin
  refine ⟨R + dist o (γ₀ • o) / 2, fun r ⟨_, x, hx⟩ ↦ ?_⟩
  obtain ⟨g, hg, hgx⟩ := hcov x
  let γ' := g * γ₀ * g⁻¹
  have h2r := hx γ' (M.subgroup.mul_mem (M.subgroup.mul_mem hg hγ₀) (M.subgroup.inv_mem hg))
    (conj_ne_one_of_ne_one hγ₀_ne)
  have hmid : dist (g • o) (γ' • (g • o)) = dist o (γ₀ • o) := by
    rw [show γ' • (g • o) = g • (γ₀ • o) by simp [γ', mul_smul], dist_smul]
  have hend : dist (γ' • (g • o)) (γ' • x) = dist x (g • o) := by rw [dist_smul, dist_comm]
  linarith [dist_triangle4 x (g • o) (γ' • (g • o)) (γ' • x)]

/-- The maximal embedded ball radius of a closed hyperbolic manifold is nonnegative. -/
theorem maxEmbeddedBallRadius_nonneg (M : ClosedHypManifold m) : 0 ≤ M.maxEmbeddedBallRadius :=
  le_csSup M.bddAbove_embeddedBallRadii
    ⟨le_rfl, HyperboloidSpace.origin, fun γ _ _ ↦ by
      linarith [dist_nonneg (x := (HyperboloidSpace.origin : HypSpace m))
        (y := γ • (HyperboloidSpace.origin : HypSpace m))]⟩

/-! ### 3. Isometries and Isometry Classes -/

/-- Two closed hyperbolic $(m + 1)$-manifolds are isometric if their holonomy lattices are
conjugate in $O^+(m + 1, 1)$. -/
def IsIsometricTo (M N : ClosedHypManifold m) : Prop :=
  ∃ g : OrthochronousLorentz (HypVec m), conjSubgroup g M.subgroup = N.subgroup

theorem isIsometricTo_def (M N : ClosedHypManifold m) : M.IsIsometricTo N =
    (∃ g : OrthochronousLorentz (HypVec m), conjSubgroup g M.subgroup = N.subgroup) := rfl

@[simp, grind =] theorem isIsometricTo_iff {M N : ClosedHypManifold m} : M.IsIsometricTo N ↔
    ∃ g : OrthochronousLorentz (HypVec m), conjSubgroup g M.subgroup = N.subgroup := Iff.rfl

private lemma conjSubgroup_inv_conj (g : OrthochronousLorentz (HypVec m))
    (Γ : Subgroup (OrthochronousLorentz (HypVec m))) :
    conjSubgroup g⁻¹ (conjSubgroup g Γ) = Γ := by
  rw [← conjSubgroup_mul, inv_mul_cancel, conjSubgroup_one]

/-- Reflexivity of `ClosedHypManifold.IsIsometricTo`. -/
theorem IsIsometricTo.refl (M : ClosedHypManifold m) : M.IsIsometricTo M :=
  ⟨1, conjSubgroup_one M.subgroup⟩

/-- Symmetry of `ClosedHypManifold.IsIsometricTo`. -/
theorem IsIsometricTo.symm {M N : ClosedHypManifold m} (h : M.IsIsometricTo N) :
    N.IsIsometricTo M := by
  obtain ⟨g, hg⟩ := h; exact ⟨g⁻¹, by rw [← hg, conjSubgroup_inv_conj]⟩

/-- Transitivity of `ClosedHypManifold.IsIsometricTo`. -/
theorem IsIsometricTo.trans {M N P : ClosedHypManifold m} (h₁ : M.IsIsometricTo N)
    (h₂ : N.IsIsometricTo P) : M.IsIsometricTo P := by
  obtain ⟨g₁, hg₁⟩ := h₁; obtain ⟨g₂, hg₂⟩ := h₂
  exact ⟨g₂ * g₁, by rw [conjSubgroup_mul, hg₁, hg₂]⟩

/-- Equivalence relation of isometry on closed hyperbolic $(m + 1)$-manifolds. -/
def isometrySetoid (m : ℕ) : Setoid (ClosedHypManifold m) where
  r := IsIsometricTo
  iseqv := ⟨IsIsometricTo.refl, IsIsometricTo.symm, IsIsometricTo.trans⟩

/-- Isometry-induced group isomorphism between holonomy lattices. -/
noncomputable def IsIsometricTo.mulEquiv {M N : ClosedHypManifold m}
    (h : M.IsIsometricTo N) : M.subgroup ≃* N.subgroup :=
  let g := Classical.choose h
  have hg : conjSubgroup g M.subgroup = N.subgroup := Classical.choose_spec h
  { toFun := fun x ↦ ⟨g * x.val * g⁻¹, hg ▸ mem_conjSubgroup_iff.mpr (by
      rw [show g⁻¹ * (g * x.val * g⁻¹) * g = x.val by group]; exact x.property)⟩
    invFun := fun y ↦ ⟨g⁻¹ * y.val * g, mem_conjSubgroup_iff.mp (hg.symm ▸ y.property)⟩
    left_inv := fun x ↦ Subtype.ext (by group)
    right_inv := fun y ↦ Subtype.ext (by group)
    map_mul' := fun x y ↦ Subtype.ext (by
      change g * (x.val * y.val) * g⁻¹ = (g * x.val * g⁻¹) * (g * y.val * g⁻¹); group) }

/-- Rank is an isometry invariant. -/
theorem IsIsometricTo.rank_eq {M N : ClosedHypManifold m} (h : M.IsIsometricTo N) :
    M.rank = N.rank :=
  le_antisymm (Group.rank_le_of_surjective h.mulEquiv.symm.toMonoidHom h.mulEquiv.symm.surjective)
    (Group.rank_le_of_surjective h.mulEquiv.toMonoidHom h.mulEquiv.surjective)

/-- Margulis numbers are preserved under isometry. -/
theorem IsIsometricTo.isMargulisNumber_iff {M N : ClosedHypManifold m} (h : M.IsIsometricTo N)
    {δ : ℝ} : M.IsMargulisNumber δ ↔ N.IsMargulisNumber δ := by
  have hfwd : ∀ {A B : ClosedHypManifold m}, A.IsIsometricTo B →
      A.IsMargulisNumber δ → B.IsMargulisNumber δ := by
    intro A B ⟨g, hg⟩ hA; refine ⟨hA.1, fun x ↦ ?_⟩
    let SA : Set (OrthochronousLorentz (HypVec m)) :=
      {γ ∈ A.subgroup | dist (g⁻¹ • x) (γ • (g⁻¹ • x)) ≤ δ}
    let SB : Set (OrthochronousLorentz (HypVec m)) :=
      {γ ∈ B.subgroup | dist x (γ • x) ≤ δ}
    have hmap : (Subgroup.closure SA).map (MulAut.conj g).toMonoidHom = Subgroup.closure SB := by
      rw [MonoidHom.map_closure]; congr 1; ext γ
      simp only [Set.mem_image, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, SA, SB,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨a, ⟨ha, hd⟩, h⟩ ↦ h ▸ ⟨hg ▸ mem_conjSubgroup_of_mem ha,
          by rw [← dist_smul g⁻¹]; simpa [mul_smul] using hd⟩,
        fun ⟨hγ, hd⟩ ↦ ⟨g⁻¹ * γ * g, ⟨mem_conjSubgroup_iff.mp (hg.symm ▸ hγ),
          by rw [← dist_smul g]; simpa [mul_smul] using hd⟩, by group⟩⟩
    obtain ⟨u, hu⟩ := (hA.2 (g⁻¹ • x)).exists_generator
    rw [← hmap]; refine ⟨⟨⟨(MulAut.conj g) u.val, Subgroup.mem_map_of_mem _ u.property⟩, fun y ↦
        ?_⟩⟩
    obtain ⟨a, ha, hay⟩ := Subgroup.mem_map.mp y.property; obtain ⟨k, hk⟩ := hu ⟨a, ha⟩
    refine ⟨k, Subtype.ext ?_⟩; change ((MulAut.conj g) u.val) ^ k = y.val
    rw [← map_zpow, show u.val ^ k = a from congrArg Subtype.val hk]; exact hay
  exact ⟨hfwd h, hfwd h.symm⟩

/-- Injectivity radius is an isometry invariant. -/
theorem IsIsometricTo.injRadius_eq {M N : ClosedHypManifold m} (h : M.IsIsometricTo N) :
    M.injRadius = N.injRadius := by
  obtain ⟨g, hg⟩ := h; rw [injRadius_def, injRadius_def]; congr 2; ext ℓ
  exact ⟨fun ⟨γ, hγ, hne, hℓ⟩ ↦ ⟨g * γ * g⁻¹, hg ▸ mem_conjSubgroup_of_mem hγ,
      conj_ne_one_of_ne_one hne, hℓ.trans (translationLength_conj g γ).symm⟩,
    fun ⟨γ, hγ, hne, hℓ⟩ ↦ ⟨g⁻¹ * γ * g, mem_conjSubgroup_iff.mp (hg.symm ▸ hγ),
      by simpa using conj_ne_one_of_ne_one (g := g⁻¹) hne,
      hℓ.trans (by simpa [mul_assoc] using translationLength_conj g (g⁻¹ * γ * g))⟩⟩

/-- Maximal embedded ball radius is an isometry invariant. -/
theorem IsIsometricTo.maxEmbeddedBallRadius_eq {M N : ClosedHypManifold m}
    (h : M.IsIsometricTo N) : M.maxEmbeddedBallRadius = N.maxEmbeddedBallRadius := by
  obtain ⟨g, hg⟩ := h; rw [maxEmbeddedBallRadius_def, maxEmbeddedBallRadius_def]; congr 1; ext r
  constructor
  · rintro ⟨hr, x, hx⟩; refine ⟨hr, g • x, fun γ hγ hne ↦ ?_⟩
    rw [show dist (g • x) (γ • (g • x)) = dist x ((g⁻¹ * γ * g) • x) by
      rw [← dist_smul g⁻¹]; simp [mul_smul]]
    exact hx _ (mem_conjSubgroup_iff.mp (hg.symm ▸ hγ))
      (by simpa using conj_ne_one_of_ne_one (g := g⁻¹) hne)
  · rintro ⟨hr, y, hy⟩; refine ⟨hr, g⁻¹ • y, fun γ hγ hne ↦ ?_⟩
    rw [show dist (g⁻¹ • y) (γ • (g⁻¹ • y)) = dist y ((g * γ * g⁻¹) • y) by
      rw [← dist_smul g]; simp [mul_smul]]
    exact hy _ (hg ▸ mem_conjSubgroup_of_mem hγ) (conj_ne_one_of_ne_one hne)

end ClosedHypManifold

/-- Isometry classes of closed hyperbolic $(m + 1)$-manifolds. -/
abbrev IsometryClass (m : ℕ) : Type := Quotient (ClosedHypManifold.isometrySetoid m)

/-- A predicate on closed hyperbolic $(m + 1)$-manifolds is invariant under isometry. -/
def IsIsometryInvariant {m : ℕ} (P : ClosedHypManifold m → Prop) : Prop :=
  ∀ ⦃M N : ClosedHypManifold m⦄, M.IsIsometricTo N → (P M ↔ P N)

theorem isIsometryInvariant_def {m : ℕ} (P : ClosedHypManifold m → Prop) :
    IsIsometryInvariant P =
      (∀ ⦃M N : ClosedHypManifold m⦄, M.IsIsometricTo N → (P M ↔ P N)) := rfl

@[simp, grind =] theorem isIsometryInvariant_iff {m : ℕ} {P : ClosedHypManifold m → Prop} :
    IsIsometryInvariant P ↔
      ∀ ⦃M N : ClosedHypManifold m⦄, M.IsIsometricTo N → (P M ↔ P N) := Iff.rfl

namespace IsometryClass

variable {m : ℕ}

/-- Rank of an isometry class of closed hyperbolic $(m + 1)$-manifolds. -/
noncomputable def rank : IsometryClass m → ℕ :=
  Quotient.lift ClosedHypManifold.rank fun _ _ h ↦ h.rank_eq

@[simp, grind =] theorem rank_mk (M : ClosedHypManifold m) :
    rank (Quotient.mk (ClosedHypManifold.isometrySetoid m) M) = M.rank := rfl

/-- Injectivity radius of an isometry class of closed hyperbolic $(m + 1)$-manifolds. -/
noncomputable def injRadius : IsometryClass m → ℝ :=
  Quotient.lift ClosedHypManifold.injRadius fun _ _ h ↦ h.injRadius_eq

@[simp, grind =] theorem injRadius_mk (M : ClosedHypManifold m) :
    injRadius (Quotient.mk (ClosedHypManifold.isometrySetoid m) M) = M.injRadius := rfl

/-- Maximal embedded ball radius of an isometry class of closed hyperbolic $(m + 1)$-manifolds. -/
noncomputable def maxEmbeddedBallRadius : IsometryClass m → ℝ :=
  Quotient.lift ClosedHypManifold.maxEmbeddedBallRadius fun _ _ h ↦ h.maxEmbeddedBallRadius_eq

@[simp, grind =] theorem maxEmbeddedBallRadius_mk (M : ClosedHypManifold m) :
    maxEmbeddedBallRadius (Quotient.mk (ClosedHypManifold.isometrySetoid m) M) =
      M.maxEmbeddedBallRadius := rfl

/-- Lift an isometry-invariant predicate from `ClosedHypManifold m` to `IsometryClass m`. -/
def liftProp (P : ClosedHypManifold m → Prop) (hP : IsIsometryInvariant P) :
    IsometryClass m → Prop :=
  Quotient.lift P fun _ _ h ↦ propext (hP h)

@[simp, grind =] theorem liftProp_mk (P : ClosedHypManifold m → Prop) (hP : IsIsometryInvariant P)
    (M : ClosedHypManifold m) :
    liftProp P hP (Quotient.mk (ClosedHypManifold.isometrySetoid m) M) = P M := rfl

/-- Every isometry class of closed hyperbolic manifolds has rank at least `1`. -/
theorem one_le_rank (q : IsometryClass m) : 1 ≤ q.rank :=
  Quotient.inductionOn q fun M ↦ M.one_le_rank

/-- Every isometry class of closed hyperbolic $(m + 1)$-manifolds with $1 \le m$ has rank at
least `2`. -/
theorem two_le_rank_of_one_le (q : IsometryClass m) (hm : 1 ≤ m) : 2 ≤ q.rank :=
  Quotient.inductionOn q fun M ↦ M.two_le_rank_of_one_le hm

end IsometryClass

/-! ### 4. Finite-Sheeted Covers and Commensurability -/

section CoversAndCommensurability

variable {m : ℕ}

/-- `M_cov` is a finite-sheeted Riemannian cover of `M` if a conjugate of its holonomy lattice is
a finite-index subgroup of `M.subgroup`. -/
def IsFiniteSheetedCover (M_cov M : ClosedHypManifold m) : Prop :=
  ∃ g : OrthochronousLorentz (HypVec m),
    conjSubgroup g M_cov.subgroup ≤ M.subgroup ∧
      (conjSubgroup g M_cov.subgroup).relIndex M.subgroup ≠ 0

theorem isFiniteSheetedCover_def (M_cov M : ClosedHypManifold m) : IsFiniteSheetedCover M_cov M =
    (∃ g : OrthochronousLorentz (HypVec m),
      conjSubgroup g M_cov.subgroup ≤ M.subgroup ∧
        (conjSubgroup g M_cov.subgroup).relIndex M.subgroup ≠ 0) := rfl

@[simp, grind =] theorem isFiniteSheetedCover_iff {M_cov M : ClosedHypManifold m} :
    IsFiniteSheetedCover M_cov M ↔
      ∃ g : OrthochronousLorentz (HypVec m),
        conjSubgroup g M_cov.subgroup ≤ M.subgroup ∧
          (conjSubgroup g M_cov.subgroup).relIndex M.subgroup ≠ 0 := Iff.rfl

/-- `M_cov` is a double cover of `M` if a conjugate of its holonomy lattice has index `2` in
`M.subgroup`. -/
def IsDoubleCover (M_cov M : ClosedHypManifold m) : Prop :=
  ∃ g : OrthochronousLorentz (HypVec m),
    conjSubgroup g M_cov.subgroup ≤ M.subgroup ∧
      (conjSubgroup g M_cov.subgroup).relIndex M.subgroup = 2

theorem isDoubleCover_def (M_cov M : ClosedHypManifold m) : IsDoubleCover M_cov M =
    (∃ g : OrthochronousLorentz (HypVec m),
      conjSubgroup g M_cov.subgroup ≤ M.subgroup ∧
        (conjSubgroup g M_cov.subgroup).relIndex M.subgroup = 2) := rfl

@[simp, grind =] theorem isDoubleCover_iff {M_cov M : ClosedHypManifold m} :
    IsDoubleCover M_cov M ↔
      ∃ g : OrthochronousLorentz (HypVec m),
        conjSubgroup g M_cov.subgroup ≤ M.subgroup ∧
          (conjSubgroup g M_cov.subgroup).relIndex M.subgroup = 2 := Iff.rfl

/-- `M_cov` is a finite-sheeted regular cyclic cover of `M` if a conjugate of its holonomy lattice
is a finite-index normal subgroup of `M.subgroup` with cyclic deck group. -/
def IsCyclicCover (M_cov M : ClosedHypManifold m) : Prop :=
  ∃ g : OrthochronousLorentz (HypVec m),
    conjSubgroup g M_cov.subgroup ≤ M.subgroup ∧
      (conjSubgroup g M_cov.subgroup).relIndex M.subgroup ≠ 0 ∧
      ∃ _ : ((conjSubgroup g M_cov.subgroup).subgroupOf M.subgroup).Normal,
        IsCyclic (M.subgroup ⧸ (conjSubgroup g M_cov.subgroup).subgroupOf M.subgroup)

theorem isCyclicCover_def (M_cov M : ClosedHypManifold m) : IsCyclicCover M_cov M =
    (∃ g : OrthochronousLorentz (HypVec m),
      conjSubgroup g M_cov.subgroup ≤ M.subgroup ∧
        (conjSubgroup g M_cov.subgroup).relIndex M.subgroup ≠ 0 ∧
        ∃ _ : ((conjSubgroup g M_cov.subgroup).subgroupOf M.subgroup).Normal,
          IsCyclic (M.subgroup ⧸ (conjSubgroup g M_cov.subgroup).subgroupOf M.subgroup)) := rfl

@[simp, grind =] theorem isCyclicCover_iff {M_cov M : ClosedHypManifold m} :
    IsCyclicCover M_cov M ↔
      ∃ g : OrthochronousLorentz (HypVec m),
        conjSubgroup g M_cov.subgroup ≤ M.subgroup ∧
          (conjSubgroup g M_cov.subgroup).relIndex M.subgroup ≠ 0 ∧
          ∃ _ : ((conjSubgroup g M_cov.subgroup).subgroupOf M.subgroup).Normal,
            IsCyclic (M.subgroup ⧸ (conjSubgroup g M_cov.subgroup).subgroupOf M.subgroup) :=
  Iff.rfl

/-- Two closed hyperbolic $(m + 1)$-manifolds are commensurable if they admit a common
finite-sheeted cover. -/
def IsCommensurable (M N : ClosedHypManifold m) : Prop :=
  ∃ P : ClosedHypManifold m, IsFiniteSheetedCover P M ∧ IsFiniteSheetedCover P N

theorem isCommensurable_def (M N : ClosedHypManifold m) : IsCommensurable M N =
    (∃ P : ClosedHypManifold m, IsFiniteSheetedCover P M ∧ IsFiniteSheetedCover P N) := rfl

@[simp, grind =] theorem isCommensurable_iff {M N : ClosedHypManifold m} : IsCommensurable M N ↔
    ∃ P : ClosedHypManifold m, IsFiniteSheetedCover P M ∧ IsFiniteSheetedCover P N := Iff.rfl

/-- Two closed hyperbolic $(m + 1)$-manifolds are cyclically commensurable if they admit a common
finite-sheeted cyclic cover. -/
def IsCyclicCommensurable (M N : ClosedHypManifold m) : Prop :=
  ∃ P : ClosedHypManifold m, IsCyclicCover P M ∧ IsCyclicCover P N

theorem isCyclicCommensurable_def (M N : ClosedHypManifold m) : IsCyclicCommensurable M N =
    (∃ P : ClosedHypManifold m, IsCyclicCover P M ∧ IsCyclicCover P N) := rfl

@[simp, grind =] theorem isCyclicCommensurable_iff {M N : ClosedHypManifold m} :
    IsCyclicCommensurable M N ↔
      ∃ P : ClosedHypManifold m, IsCyclicCover P M ∧ IsCyclicCover P N := Iff.rfl

/-- Every double cover is a finite-sheeted cover. -/
theorem IsDoubleCover.isFiniteSheetedCover {M_cov M : ClosedHypManifold m}
    (h : IsDoubleCover M_cov M) : IsFiniteSheetedCover M_cov M :=
  let ⟨g, hle, hidx⟩ := h; ⟨g, hle, by omega⟩

/-- Every finite-sheeted cyclic cover is a finite-sheeted cover. -/
theorem IsCyclicCover.isFiniteSheetedCover {M_cov M : ClosedHypManifold m}
    (h : IsCyclicCover M_cov M) : IsFiniteSheetedCover M_cov M :=
  let ⟨g, hle, hidx, _⟩ := h; ⟨g, hle, hidx⟩

/-- Cyclic commensurability implies commensurability. -/
theorem IsCyclicCommensurable.isCommensurable {M N : ClosedHypManifold m}
    (h : IsCyclicCommensurable M N) : IsCommensurable M N :=
  let ⟨P, hPM, hPN⟩ := h; ⟨P, hPM.isFiniteSheetedCover, hPN.isFiniteSheetedCover⟩

/-- Every closed hyperbolic manifold is a finite-sheeted cover of itself. -/
theorem IsFiniteSheetedCover.refl (M : ClosedHypManifold m) : IsFiniteSheetedCover M M :=
  ⟨1, by rw [conjSubgroup_one], by rw [conjSubgroup_one, Subgroup.relIndex_self]; decide⟩

/-- Finite-sheeted covering of closed hyperbolic manifolds is transitive. -/
theorem IsFiniteSheetedCover.trans {M₁ M₂ M₃ : ClosedHypManifold m}
    (h₁ : IsFiniteSheetedCover M₁ M₂) (h₂ : IsFiniteSheetedCover M₂ M₃) :
    IsFiniteSheetedCover M₁ M₃ := by
  obtain ⟨g₁, hle₁, hidx₁⟩ := h₁; obtain ⟨g₂, hle₂, hidx₂⟩ := h₂
  have hHK : conjSubgroup (g₂ * g₁) M₁.subgroup ≤ conjSubgroup g₂ M₂.subgroup := by
    rw [conjSubgroup_mul]; exact conjSubgroup_mono g₂ hle₁
  have hmul :
      (conjSubgroup (g₂ * g₁) M₁.subgroup).relIndex (conjSubgroup g₂ M₂.subgroup) *
        (conjSubgroup g₂ M₂.subgroup).relIndex M₃.subgroup =
      (conjSubgroup (g₂ * g₁) M₁.subgroup).relIndex M₃.subgroup :=
    Subgroup.relIndex_mul_relIndex _ _ _ hHK hle₂
  have hidxHK :
      (conjSubgroup (g₂ * g₁) M₁.subgroup).relIndex (conjSubgroup g₂ M₂.subgroup) ≠ 0 := by
    rw [conjSubgroup_mul, relIndex_conjSubgroup]; exact hidx₁
  exact ⟨g₂ * g₁, hHK.trans hle₂, by rw [← hmul]; exact mul_ne_zero hidxHK hidx₂⟩

/-- Every closed hyperbolic manifold is a cyclic cover of itself. -/
theorem IsCyclicCover.refl (M : ClosedHypManifold m) : IsCyclicCover M M := by
  refine ⟨1, by rw [conjSubgroup_one],
    by rw [conjSubgroup_one, Subgroup.relIndex_self]; decide, ?_⟩
  rw [conjSubgroup_one, Subgroup.subgroupOf_self]
  exact ⟨inferInstance, ⟨⟨1, fun q ↦ ⟨0, QuotientGroup.induction_on q fun x ↦ by
    change (1 : M.subgroup ⧸ (⊤ : Subgroup M.subgroup)) ^ (0 : ℤ) = QuotientGroup.mk x
    rw [zpow_zero]; exact ((QuotientGroup.eq_one_iff x).mpr (Subgroup.mem_top x)).symm⟩⟩⟩⟩

/-- Commensurability is reflexive. -/
theorem IsCommensurable.refl (M : ClosedHypManifold m) : IsCommensurable M M :=
  ⟨M, .refl M, .refl M⟩

/-- Commensurability is symmetric. -/
theorem IsCommensurable.symm {M N : ClosedHypManifold m} (h : IsCommensurable M N) :
    IsCommensurable N M := let ⟨P, hPM, hPN⟩ := h; ⟨P, hPN, hPM⟩

/-- Cyclic commensurability is reflexive. -/
theorem IsCyclicCommensurable.refl (M : ClosedHypManifold m) : IsCyclicCommensurable M M :=
  ⟨M, .refl M, .refl M⟩

/-- Cyclic commensurability is symmetric. -/
theorem IsCyclicCommensurable.symm {M N : ClosedHypManifold m} (h : IsCyclicCommensurable M N) :
    IsCyclicCommensurable N M := let ⟨P, hPM, hPN⟩ := h; ⟨P, hPN, hPM⟩

private lemma conjSubgroup_comp_triple (gB g gA : OrthochronousLorentz (HypVec m))
    {A₁ A₂ : Subgroup (OrthochronousLorentz (HypVec m))}
    (hgA : conjSubgroup gA A₁ = A₂) :
    conjSubgroup (gB * g * gA⁻¹) A₂ = conjSubgroup gB (conjSubgroup g A₁) := by
  ext x; rw [mem_conjSubgroup_iff, ← hgA, mem_conjSubgroup_iff, mem_conjSubgroup_iff,
    mem_conjSubgroup_iff]
  rw [show gA⁻¹ * ((gB * g * gA⁻¹)⁻¹ * x * (gB * g * gA⁻¹)) * gA =
    g⁻¹ * (gB⁻¹ * x * gB) * g by group]

/-- Finite-sheeted covering is invariant under isometry in both arguments. -/
theorem isFiniteSheetedCover_congr {M₁ M₂ N₁ N₂ : ClosedHypManifold m}
    (hM : M₁.IsIsometricTo M₂) (hN : N₁.IsIsometricTo N₂) :
    IsFiniteSheetedCover M₁ N₁ ↔ IsFiniteSheetedCover M₂ N₂ := by
  have hfwd : ∀ {A₁ A₂ B₁ B₂ : ClosedHypManifold m}, A₁.IsIsometricTo A₂ → B₁.IsIsometricTo B₂ →
      IsFiniteSheetedCover A₁ B₁ → IsFiniteSheetedCover A₂ B₂ := by
    intro A₁ A₂ B₁ B₂ ⟨gA, hgA⟩ ⟨gB, hgB⟩ ⟨g, hle, hidx⟩
    have hsub := conjSubgroup_comp_triple gB g gA hgA
    exact ⟨gB * g * gA⁻¹, by rw [hsub, ← hgB]; exact Subgroup.map_mono hle,
      by rw [hsub, ← hgB, relIndex_conjSubgroup]; exact hidx⟩
  exact ⟨hfwd hM hN, hfwd hM.symm hN.symm⟩

/-- Double covering is invariant under isometry in both arguments. -/
theorem isDoubleCover_congr {M₁ M₂ N₁ N₂ : ClosedHypManifold m}
    (hM : M₁.IsIsometricTo M₂) (hN : N₁.IsIsometricTo N₂) :
    IsDoubleCover M₁ N₁ ↔ IsDoubleCover M₂ N₂ := by
  have hfwd : ∀ {A₁ A₂ B₁ B₂ : ClosedHypManifold m}, A₁.IsIsometricTo A₂ → B₁.IsIsometricTo B₂ →
      IsDoubleCover A₁ B₁ → IsDoubleCover A₂ B₂ := by
    intro A₁ A₂ B₁ B₂ ⟨gA, hgA⟩ ⟨gB, hgB⟩ ⟨g, hle, hidx⟩
    have hsub := conjSubgroup_comp_triple gB g gA hgA
    exact ⟨gB * g * gA⁻¹, by rw [hsub, ← hgB]; exact Subgroup.map_mono hle,
      by rw [hsub, ← hgB, relIndex_conjSubgroup]; exact hidx⟩
  exact ⟨hfwd hM hN, hfwd hM.symm hN.symm⟩

/-- Cyclic covering is invariant under isometry in both arguments. -/
theorem isCyclicCover_congr {M₁ M₂ N₁ N₂ : ClosedHypManifold m}
    (hM : M₁.IsIsometricTo M₂) (hN : N₁.IsIsometricTo N₂) :
    IsCyclicCover M₁ N₁ ↔ IsCyclicCover M₂ N₂ := by
  have hfwd : ∀ {A₁ A₂ B₁ B₂ : ClosedHypManifold m}, A₁.IsIsometricTo A₂ → B₁.IsIsometricTo B₂ →
      IsCyclicCover A₁ B₁ → IsCyclicCover A₂ B₂ := by
    intro A₁ A₂ B₁ B₂ ⟨gA, hgA⟩ ⟨gB, hgB⟩ ⟨g, hle, hidx, hnorm, hcyc⟩
    have hsub := conjSubgroup_comp_triple gB g gA hgA
    refine ⟨gB * g * gA⁻¹, by rw [hsub, ← hgB]; exact Subgroup.map_mono hle,
      by rw [hsub, ← hgB, relIndex_conjSubgroup]; exact hidx, ?_⟩
    let eB : B₁.subgroup ≃* B₂.subgroup :=
      { toFun := fun x ↦ ⟨gB * x.val * gB⁻¹, hgB ▸ mem_conjSubgroup_iff.mpr (by
          rw [show gB⁻¹ * (gB * x.val * gB⁻¹) * gB = x.val by group]; exact x.property)⟩
        invFun := fun y ↦ ⟨gB⁻¹ * y.val * gB, mem_conjSubgroup_iff.mp (hgB.symm ▸ y.property)⟩
        left_inv := fun x ↦ Subtype.ext (by group)
        right_inv := fun y ↦ Subtype.ext (by group)
        map_mul' := fun x y ↦ Subtype.ext (by
          change gB * (x.val * y.val) * gB⁻¹ = (gB * x.val * gB⁻¹) * (gB * y.val * gB⁻¹); group) }
    let H₁ := (conjSubgroup g A₁.subgroup).subgroupOf B₁.subgroup
    have hmap_eq : H₁.map eB.toMonoidHom =
        (conjSubgroup (gB * g * gA⁻¹) A₂.subgroup).subgroupOf B₂.subgroup := by
      ext ⟨y, hy⟩; rw [Subgroup.mem_map, Subgroup.mem_subgroupOf, hsub]
      refine ⟨fun ⟨⟨x, _⟩, hxH, hxy⟩ ↦ ?_, fun hy' ↦
        ⟨⟨gB⁻¹ * y * gB, mem_conjSubgroup_iff.mp (hgB.symm ▸ hy)⟩, mem_conjSubgroup_iff.mp hy',
          Subtype.ext (by change gB * (gB⁻¹ * y * gB) * gB⁻¹ = y; group)⟩⟩
      change y ∈ conjSubgroup gB (conjSubgroup g A₁.subgroup)
      rw [← show gB * x * gB⁻¹ = y from congrArg Subtype.val hxy, mem_conjSubgroup_iff]
      rw [show gB⁻¹ * (gB * x * gB⁻¹) * gB = x by group]; exact hxH
    have _ : (H₁.map eB.toMonoidHom).Normal := hnorm.map eB.toMonoidHom eB.surjective
    have hnorm₂ :
        ((conjSubgroup (gB * g * gA⁻¹) A₂.subgroup).subgroupOf B₂.subgroup).Normal := by
      rw [← hmap_eq]; exact inferInstance
    refine ⟨hnorm₂, ?_⟩
    let eQ := (QuotientGroup.congr H₁ (H₁.map eB.toMonoidHom) eB rfl).trans
      (QuotientGroup.quotientMulEquivOfEq hmap_eq)
    obtain ⟨u, hu⟩ := hcyc.exists_generator
    refine ⟨⟨eQ u, fun z ↦ ?_⟩⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hu (eQ.symm z))
    exact ⟨k, by change eQ u ^ k = z; rw [← map_zpow, hk, eQ.apply_symm_apply]⟩
  exact ⟨hfwd hM hN, hfwd hM.symm hN.symm⟩

/-- Commensurability is invariant under isometry in both arguments. -/
theorem isCommensurable_congr {M₁ M₂ N₁ N₂ : ClosedHypManifold m}
    (hM : M₁.IsIsometricTo M₂) (hN : N₁.IsIsometricTo N₂) :
    IsCommensurable M₁ N₁ ↔ IsCommensurable M₂ N₂ :=
  ⟨fun ⟨P, h1, h2⟩ ↦ ⟨P, (isFiniteSheetedCover_congr (.refl P) hM).mp h1,
      (isFiniteSheetedCover_congr (.refl P) hN).mp h2⟩,
   fun ⟨P, h1, h2⟩ ↦ ⟨P, (isFiniteSheetedCover_congr (.refl P) hM).mpr h1,
      (isFiniteSheetedCover_congr (.refl P) hN).mpr h2⟩⟩

/-- Cyclic commensurability is invariant under isometry in both arguments. -/
theorem isCyclicCommensurable_congr {M₁ M₂ N₁ N₂ : ClosedHypManifold m}
    (hM : M₁.IsIsometricTo M₂) (hN : N₁.IsIsometricTo N₂) :
    IsCyclicCommensurable M₁ N₁ ↔ IsCyclicCommensurable M₂ N₂ :=
  ⟨fun ⟨P, h1, h2⟩ ↦ ⟨P, (isCyclicCover_congr (.refl P) hM).mp h1,
      (isCyclicCover_congr (.refl P) hN).mp h2⟩,
   fun ⟨P, h1, h2⟩ ↦ ⟨P, (isCyclicCover_congr (.refl P) hM).mpr h1,
      (isCyclicCover_congr (.refl P) hN).mpr h2⟩⟩

/-- If `M_cov` is a double cover of `M` and `M_cov` is cyclically commensurable with `N`, then
`M` and `N` are commensurable. -/
theorem IsCommensurable.of_isDoubleCover_of_isCyclicCommensurable
    {M M_cov N : ClosedHypManifold m} (hcov : IsDoubleCover M_cov M)
    (hcyc : IsCyclicCommensurable M_cov N) : IsCommensurable M N :=
  let ⟨P, hPM_cov, hPN⟩ := hcyc
  ⟨P, hPM_cov.isFiniteSheetedCover.trans hcov.isFiniteSheetedCover, hPN.isFiniteSheetedCover⟩

/-- Isometric closed hyperbolic manifolds are commensurable. -/
theorem IsCommensurable.of_isIsometricTo {M N : ClosedHypManifold m}
    (h : M.IsIsometricTo N) : IsCommensurable M N :=
  (isCommensurable_congr (.refl M) h).mp (.refl M)

/-- Isometric closed hyperbolic manifolds are cyclically commensurable. -/
theorem IsCyclicCommensurable.of_isIsometricTo {M N : ClosedHypManifold m}
    (h : M.IsIsometricTo N) : IsCyclicCommensurable M N :=
  (isCyclicCommensurable_congr (.refl M) h).mp (.refl M)

/-- If two closed hyperbolic $(m + 1)$-manifolds `M` and `N` are commensurable, then a conjugate of
`M.subgroup` in $O^+(m + 1, 1)$ is commensurable with `N.subgroup` (`Subgroup.Commensurable`). -/
theorem ClosedHypManifold.exists_conj_commensurable_of_isCommensurable {M N : ClosedHypManifold m}
    (h : IsCommensurable M N) :
    ∃ g : OrthochronousLorentz (HypVec m),
      Subgroup.Commensurable (conjSubgroup g M.subgroup) N.subgroup := by
  obtain ⟨P, ⟨g₁, hle₁, hidx₁⟩, ⟨g₂, hle₂, hidx₂⟩⟩ := h
  refine ⟨g₂ * g₁⁻¹, ?_⟩
  let K := conjSubgroup g₂ P.subgroup
  have hK_conj : K = conjSubgroup (g₂ * g₁⁻¹) (conjSubgroup g₁ P.subgroup) := by
    rw [conjSubgroup_mul, ClosedHypManifold.conjSubgroup_inv_conj]
  have hK_le₁ : K ≤ conjSubgroup (g₂ * g₁⁻¹) M.subgroup := by
    rw [hK_conj]; exact conjSubgroup_mono _ hle₁
  have _ : K.IsFiniteRelIndex (conjSubgroup (g₂ * g₁⁻¹) M.subgroup) :=
    Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr (by
      rw [hK_conj, relIndex_conjSubgroup]; exact hidx₁)
  have _ : K.IsFiniteRelIndex N.subgroup :=
    Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr hidx₂
  exact ⟨Subgroup.isFiniteRelIndex_of_le_left N.subgroup hK_le₁,
    Subgroup.isFiniteRelIndex_of_le_left (conjSubgroup (g₂ * g₁⁻¹) M.subgroup) hle₂⟩

end CoversAndCommensurability

/-! ### 5. Dimension-1 ($m = 0$) Closed Hyperbolic Circle Witness -/

section CircleManifold

private lemma lorentzBoost_zpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) (k : ℤ) :
    lorentzBoost (E := E) t ^ k = lorentzBoost (E := E) ((k : ℝ) * t) := by
  cases k with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast] using
      lorentzBoost_pow (E := E) t n
  | negSucc n =>
    rw [zpow_negSucc, lorentzBoost_pow, lorentzBoost_inv]
    congr 1; simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]; ring

private lemma lorentzBoost_injective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Function.Injective (lorentzBoost (E := E)) := fun _ _ hst ↦
  Real.sinh_injective (by
    simpa only [lorentzBoost_apply_base, WithLp.toLp_snd] using
      congrArg (fun g : OrthochronousLorentz (WithLp 2 (E × ℝ)) ↦ (g (1, 0)).2.snd) hst)

private lemma translationLength_lorentzBoost_zpow {L : ℝ} (hL : 0 < L) (k : ℤ) :
    translationLength
      ((lorentzBoostSO (E := EuclideanSpace ℝ (Fin 0)) L :
        OrthochronousLorentz (HypVec 0)) ^ k) = |(k : ℝ)| * L := by
  rw [coe_lorentzBoostSO, lorentzBoost_zpow, lorentzBoost_eq_similarity,
    translationLength_lorentzSimilarity, Real.log_exp, abs_mul, abs_of_pos hL]

/-- Concrete closed hyperbolic $1$-manifold (a circle of circumference $L > 0$), realized as
$\langle a_L \rangle \backslash \mathbb{H}^1$ inside `ClosedHypManifold 0`. -/
noncomputable def circleManifold (L : ℝ) (hL : 0 < L) : ClosedHypManifold 0 where
  subgroup := Subgroup.zpowers
    (lorentzBoostSO (E := EuclideanSpace ℝ (Fin 0)) L : OrthochronousLorentz (HypVec 0))
  le_special := Subgroup.zpowers_le.mpr (lorentzBoost_mem_SO L)
  discrete := by
    rw [discreteTopology_iff_isOpen_singleton]; rintro ⟨g, hg⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    let v₀ : ℝ × HypVec 0 := (1, 0)
    have hcont : Continuous (fun x : OrthochronousLorentz (HypVec 0) ↦ (x v₀).2.snd) :=
      (continuous_snd.comp (WithLp.homeomorphProd 2 (EuclideanSpace ℝ (Fin 0)) ℝ).continuous).comp
        (continuous_snd.comp ((ContinuousLinearMap.apply ℝ (ℝ × HypVec 0) v₀).continuous.comp
          (OrthochronousLorentz.isInducing_toCLM (V := HypVec 0)).continuous))
    let s₀ : ℝ := Real.sinh ((k : ℝ) * L)
    let ε : ℝ := min (Real.sinh (((k : ℝ) + 1) * L) - s₀) (s₀ - Real.sinh (((k : ℝ) - 1) * L))
    have hε : 0 < ε := lt_min (sub_pos.mpr (Real.sinh_strictMono (by linarith)))
      (sub_pos.mpr (Real.sinh_strictMono (by linarith)))
    rw [isOpen_induced_iff]
    refine ⟨(fun x ↦ (x v₀).2.snd) ⁻¹' Metric.ball s₀ ε, Metric.isOpen_ball.preimage hcont, ?_⟩
    ext ⟨y, hy⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq, Metric.mem_ball,
      Real.dist_eq, v₀]
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    simp only [coe_lorentzBoostSO, lorentzBoost_zpow, lorentzBoost_apply_base, WithLp.toLp_snd]
    refine ⟨fun hlt ↦ ?_, fun heq ↦ by
      rw [lorentzBoost_injective heq, sub_self, abs_zero]; exact hε⟩
    suffices j = k by rw [this]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt_jk | hgt_jk
    · have hle : (j : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt_jk
      have hsh := Real.sinh_strictMono.monotone (show (j : ℝ) * L ≤ ((k : ℝ) - 1) * L by nlinarith)
      linarith [(abs_lt.mp hlt).1, min_le_right (Real.sinh (((k : ℝ) + 1) * L) - s₀)
        (s₀ - Real.sinh (((k : ℝ) - 1) * L))]
    · have hge : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt_jk
      have hsh := Real.sinh_strictMono.monotone (show ((k : ℝ) + 1) * L ≤ (j : ℝ) * L by nlinarith)
      linarith [(abs_lt.mp hlt).2, min_le_left (Real.sinh (((k : ℝ) + 1) * L) - s₀)
        (s₀ - Real.sinh (((k : ℝ) - 1) * L))]
  torsionFree := by
    intro γ hγ hne n hn hpow; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hγ
    simp only [coe_lorentzBoostSO, lorentzBoost_zpow] at hne hpow
    rw [lorentzBoost_pow, ← lorentzBoost_zero] at hpow
    have h1 := (mul_eq_zero.mp (lorentzBoost_injective hpow)).resolve_left
      (Nat.cast_ne_zero.mpr hn.ne')
    have hk0 : k = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hL.ne')
    subst hk0; simp only [Int.cast_zero, zero_mul, lorentzBoost_zero] at hne; exact hne rfl
  noParabolics := by
    intro γ hγ hpara; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hγ
    have h0 : |(k : ℝ)| * L = 0 := (translationLength_lorentzBoost_zpow hL k).symm.trans hpara.2
    have hk0 : k = 0 :=
      Int.cast_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hL.ne'))
    subst hk0; exact hpara.ne_one (zpow_zero _)
  fg := inferInstance
  cocompact := by
    refine ⟨L, hL.le, fun x ↦ ?_⟩
    let s : ℝ := Real.arsinh (x.toHyperboloid.val.2.snd)
    have hfst_zero : x.toHyperboloid.val.2.fst = 0 := Subsingleton.elim _ _
    have hx_time : x.toHyperboloid.val.1 = Real.cosh s := by
      have hsq := x.time_sq
      rw [WithLp.prod_norm_sq_eq_of_L2, hfst_zero, norm_zero, zero_pow two_ne_zero, zero_add,
        Real.norm_eq_abs, sq_abs] at hsq
      have hch := Real.cosh_sq_sub_sinh_sq s; rw [Real.sinh_arsinh] at hch
      nlinarith [x.time_pos, Real.cosh_pos s]
    let o0 : HypSpace 0 := HyperboloidSpace.origin
    have hx_eq : x = lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) s • o0 := by
      apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
      rw [HyperboloidSpace.toHyperboloid_smul, OrthochronousLorentz.coe_smul_hyperboloid,
        HyperboloidSpace.val_origin, lorentzBoost_apply_base]
      exact Prod.ext hx_time ((WithLp.ext_iff 2).mpr (Prod.ext hfst_zero
        (show x.toHyperboloid.val.2.snd = Real.sinh s from (Real.sinh_arsinh _).symm)))
    let k : ℤ := Int.floor (s / L)
    refine ⟨(lorentzBoostSO (E := EuclideanSpace ℝ (Fin 0)) L :
      OrthochronousLorentz (HypVec 0)) ^ k, Subgroup.zpow_mem_zpowers _ _, ?_⟩
    rw [coe_lorentzBoostSO, lorentzBoost_zpow, hx_eq]
    have hdist : dist (lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) s • o0)
        (lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) ((k : ℝ) * L) • o0) =
        |s - (k : ℝ) * L| := by
      rw [← dist_smul (lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) (-((k : ℝ) * L))),
        ← mul_smul, ← mul_smul, ← lorentzBoost_add, ← lorentzBoost_add,
        neg_add_cancel, lorentzBoost_zero, one_smul]
      refine Real.cosh_injOn (Set.mem_Ici.mpr dist_nonneg) (Set.mem_Ici.mpr (abs_nonneg _)) ?_
      rw [dist_comm, HyperboloidSpace.cosh_dist, HyperboloidSpace.val_origin,
        HyperboloidSpace.toHyperboloid_smul, OrthochronousLorentz.coe_smul_hyperboloid,
        HyperboloidSpace.val_origin, lorentzBoost_apply_base, lorentzForm_apply]
      simp [neg_add_eq_sub, Real.cosh_abs]
    change dist (lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) s • o0)
      (lorentzBoost (E := EuclideanSpace ℝ (Fin 0)) ((k : ℝ) * L) • o0) ≤ L
    rw [hdist]
    have h1 := (le_div_iff₀ hL).mp (Int.floor_le (s / L))
    have h2 := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (s / L))
    rw [abs_of_nonneg (by linarith)]; linarith

/-- `ClosedHypManifold 0` is inhabited (witnessed by `circleManifold 1 zero_lt_one`). -/
instance instNonemptyClosedHypManifoldZero : Nonempty (ClosedHypManifold 0) :=
  ⟨circleManifold 1 zero_lt_one⟩

private lemma circleManifold_isCyclic (L : ℝ) (hL : 0 < L) :
    IsCyclic (circleManifold L hL).subgroup :=
  ⟨⟨⟨_, Subgroup.mem_zpowers _⟩, fun ⟨_, hy⟩ ↦
    let ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy; ⟨k, Subtype.ext hk⟩⟩⟩

/-- The circle manifold `circleManifold L hL` has rank `1`. -/
theorem circleManifold_rank (L : ℝ) (hL : 0 < L) : (circleManifold L hL).rank = 1 := by
  have hle : (circleManifold L hL).rank ≤ 1 :=
    Group.rank_le_one_iff_isCyclic.mpr (circleManifold_isCyclic L hL)
  have hge := (circleManifold L hL).one_le_rank
  omega

/-- Every $\delta > 0$ is a Margulis number for `circleManifold L hL`. -/
theorem circleManifold_isMargulisNumber (L : ℝ) (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ) :
    (circleManifold L hL).IsMargulisNumber δ := by
  refine ⟨hδ, fun x ↦ ?_⟩
  have hle : Subgroup.closure {γ ∈ (circleManifold L hL).subgroup | dist x (γ • x) ≤ δ} ≤
      (circleManifold L hL).subgroup := Subgroup.closure_le _ |>.mpr fun _ h ↦ h.1
  exact @Subgroup.isCyclic_of_le _ _ _ (circleManifold L hL).subgroup hle
    (circleManifold_isCyclic L hL)

/-- The injectivity radius of `circleManifold L hL` is $L / 2$. -/
theorem circleManifold_injRadius (L : ℝ) (hL : 0 < L) :
    (circleManifold L hL).injRadius = L / 2 := by
  apply le_antisymm
  · let g₀ : OrthochronousLorentz (HypVec 0) :=
      lorentzBoostSO (E := EuclideanSpace ℝ (Fin 0)) L
    have hne : g₀ ≠ 1 := fun h1 ↦ hL.ne' (lorentzBoost_injective (by
      rwa [show g₀ = lorentzBoost L from rfl, ← lorentzBoost_zero] at h1))
    have hlen : translationLength g₀ = L := by
      simpa only [zpow_one, Int.cast_one, abs_one, one_mul] using
        translationLength_lorentzBoost_zpow hL 1
    linarith [(circleManifold L hL).injRadius_le_half_translationLength
      (Subgroup.mem_zpowers g₀) hne]
  · refine ClosedHypManifold.le_injRadius_of_forall fun γ hγ hne ↦ ?_
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hγ
    have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by
      exact_mod_cast Int.one_le_abs (fun h0 ↦ hne (by simp [h0]))
    rw [translationLength_lorentzBoost_zpow hL k]; nlinarith

end CircleManifold

end TauCeti
