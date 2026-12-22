module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Invariant Lorentzian Cone Fields and the Hadamard–Perron Graph Transform

Split unstable/stable norm cones on $E_s \times E_u$, Lipschitz graphs and transverse intersections,
uniform unstable cone expansion, block-perturbation cone criteria, and Hadamard's graph transform.

## Main declarations

- `Dynamics.unstableNormCone`, `Dynamics.stableNormCone`, `Dynamics.unstableLipGraph`,
  `Dynamics.stableLipGraph`, `Dynamics.unstableLipGraphHomeomorph`,
  `Dynamics.stableLipGraphHomeomorph`, `Dynamics.transverseGraphInter`.
- `Dynamics.HasUnstableConeExpansion`, `Dynamics.blockPerturbedMap`,
  `Dynamics.hasUnstableConeExpansion_blockPerturbedMap`,
  `Dynamics.hasUnstableConeExpansion_blockPerturbedMap_addMonoidHom`.
- `Dynamics.boundedUnstableGraphSet`, `Dynamics.unstableGraphBaseMap`,
  `Dynamics.unstableGraphBaseHomeomorph`, `Dynamics.unstableHadamardTransform`,
  `Dynamics.contractingWith_unstableHadamardTransform`, `Dynamics.unstableHadamardFixedPt`,
  `Dynamics.existsUnique_mem_boundedUnstableGraphSet_image_eq`.
-/

@[expose] public section

namespace Dynamics

open Set Function Filter Topology Metric
open scoped NNReal BoundedContinuousFunction

/-! ### Split unstable and stable norm cones and transversality -/

section SplitNormCones
section Seminormed
variable (Es Eu : Type*) [SeminormedAddCommGroup Es] [SeminormedAddCommGroup Eu]
/-- The $\gamma$-unstable norm cone $\mathcal{C}^u_\gamma(E_s, E_u) = \{(v_s, v_u) \mid
\|v_s\| \le \gamma \|v_u\|\}$. -/
def unstableNormCone (γ : ℝ) : Set (Es × Eu) := {v | ‖v.1‖ ≤ γ * ‖v.2‖}

lemma unstableNormCone_def (γ : ℝ) : unstableNormCone Es Eu γ = {v | ‖v.1‖ ≤ γ * ‖v.2‖} := rfl

/-- The $\gamma$-stable norm cone $\mathcal{C}^s_\gamma(E_s, E_u) = \{(v_s, v_u) \mid
\|v_u\| \le \gamma \|v_s\|\}$. -/
def stableNormCone (γ : ℝ) : Set (Es × Eu) := {v | ‖v.2‖ ≤ γ * ‖v.1‖}

lemma stableNormCone_def (γ : ℝ) : stableNormCone Es Eu γ = {v | ‖v.2‖ ≤ γ * ‖v.1‖} := rfl
end Seminormed

section SeminormedLemmas
variable {Es Eu : Type*} [SeminormedAddCommGroup Es] [SeminormedAddCommGroup Eu]
@[simp, grind =] lemma mem_unstableNormCone_iff {γ : ℝ} {v : Es × Eu} :
    v ∈ unstableNormCone Es Eu γ ↔ ‖v.1‖ ≤ γ * ‖v.2‖ := Iff.rfl

@[simp, grind =] lemma mem_stableNormCone_iff {γ : ℝ} {v : Es × Eu} :
    v ∈ stableNormCone Es Eu γ ↔ ‖v.2‖ ≤ γ * ‖v.1‖ := Iff.rfl

/-- The $\gamma$-unstable cone $\mathcal{C}^u_\gamma(E_s, E_u)$ is closed in $E_s \times E_u$. -/
theorem isClosed_unstableNormCone (γ : ℝ) : IsClosed (unstableNormCone Es Eu γ) :=
  isClosed_le (continuous_norm.comp continuous_fst)
    (continuous_const.mul (continuous_norm.comp continuous_snd))

/-- The $\gamma$-stable cone $\mathcal{C}^s_\gamma(E_s, E_u)$ is closed in $E_s \times E_u$. -/
theorem isClosed_stableNormCone (γ : ℝ) : IsClosed (stableNormCone Es Eu γ) :=
  isClosed_le (continuous_norm.comp continuous_snd)
    (continuous_const.mul (continuous_norm.comp continuous_fst))

lemma zero_mem_unstableNormCone (γ : ℝ) : (0 : Es × Eu) ∈ unstableNormCone Es Eu γ := by simp

lemma zero_mem_stableNormCone (γ : ℝ) : (0 : Es × Eu) ∈ stableNormCone Es Eu γ := by simp

lemma neg_mem_unstableNormCone_iff {γ : ℝ} {v : Es × Eu} :
    -v ∈ unstableNormCone Es Eu γ ↔ v ∈ unstableNormCone Es Eu γ := by simp

lemma neg_mem_stableNormCone_iff {γ : ℝ} {v : Es × Eu} :
    -v ∈ stableNormCone Es Eu γ ↔ v ∈ stableNormCone Es Eu γ := by simp

/-- Preimage of $\mathcal{C}^s_\gamma(E_u, E_s)$ under swap is $\mathcal{C}^u_\gamma(E_s, E_u)$. -/
@[simp] theorem preimage_swap_stableNormCone (γ : ℝ) :
    Prod.swap ⁻¹' stableNormCone Eu Es γ = unstableNormCone Es Eu γ := rfl

/-- Coordinate swap maps $\mathcal{C}^u_\gamma(E_s, E_u)$ onto $\mathcal{C}^s_\gamma(E_u, E_s)$. -/
@[simp] theorem image_swap_unstableNormCone (γ : ℝ) :
    Prod.swap '' unstableNormCone Es Eu γ = stableNormCone Eu Es γ := by
  ext ⟨y, x⟩; exact ⟨by rintro ⟨⟨_, _⟩, hv, heq⟩; cases heq; exact hv, fun hv ↦ ⟨(x, y), hv, rfl⟩⟩

/-- Monotonicity of $\mathcal{C}^u_\gamma(E_s, E_u)$ in the aperture parameter $\gamma$. -/
theorem unstableNormCone_mono {γ γ' : ℝ} (h : γ ≤ γ') :
    unstableNormCone Es Eu γ ⊆ unstableNormCone Es Eu γ' :=
  fun _ hv ↦ hv.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- Monotonicity of $\mathcal{C}^s_\gamma(E_s, E_u)$ in the aperture parameter $\gamma$. -/
theorem stableNormCone_mono {γ γ' : ℝ} (h : γ ≤ γ') :
    stableNormCone Es Eu γ ⊆ stableNormCone Es Eu γ' :=
  fun _ hv ↦ hv.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- On $\mathcal{C}^u_\gamma(E_s, E_u)$ with $\gamma \le 1$, $\|v\| = \|v_u\|$. -/
theorem norm_eq_norm_snd_of_mem_unstableNormCone {γ : ℝ} (hγ : γ ≤ 1) {v : Es × Eu}
    (hv : v ∈ unstableNormCone Es Eu γ) : ‖v‖ = ‖v.2‖ :=
  (Prod.norm_def v).trans <| max_eq_right <|
    hv.trans ((mul_le_mul_of_nonneg_right hγ (norm_nonneg v.2)).trans_eq (one_mul _))
end SeminormedLemmas

section ScalarInvariance
variable {𝕜 Es Eu : Type*} [NormedField 𝕜]
  [SeminormedAddCommGroup Es] [NormedSpace 𝕜 Es] [SeminormedAddCommGroup Eu] [NormedSpace 𝕜 Eu]
/-- Scalar multiplication preserves $\mathcal{C}^u_\gamma(E_s, E_u)$ over any normed field. -/
theorem smul_mem_unstableNormCone (c : 𝕜) {γ : ℝ} {v : Es × Eu}
    (hv : v ∈ unstableNormCone Es Eu γ) : c • v ∈ unstableNormCone Es Eu γ := by
  simp only [mem_unstableNormCone_iff, Prod.smul_fst, Prod.smul_snd, norm_smul]
  exact (mul_le_mul_of_nonneg_left hv (norm_nonneg c)).trans_eq (mul_left_comm ‖c‖ γ ‖v.2‖)

/-- Scalar multiplication preserves $\mathcal{C}^s_\gamma(E_s, E_u)$ over any normed field. -/
theorem smul_mem_stableNormCone (c : 𝕜) {γ : ℝ} {v : Es × Eu}
    (hv : v ∈ stableNormCone Es Eu γ) : c • v ∈ stableNormCone Es Eu γ := by
  simp only [mem_stableNormCone_iff, Prod.smul_fst, Prod.smul_snd, norm_smul]
  exact (mul_le_mul_of_nonneg_left hv (norm_nonneg c)).trans_eq (mul_left_comm ‖c‖ γ ‖v.1‖)
end ScalarInvariance

section Transversality
variable {Es Eu : Type*} [NormedAddCommGroup Es] [NormedAddCommGroup Eu]
/-- Any vector in $\mathcal{C}^u_\gamma(E_s, E_u) \cap \mathcal{C}^s_{\gamma'}(E_s, E_u)$ vanishes
whenever $\gamma \gamma' < 1$. -/
theorem eq_zero_of_mem_unstableNormCone_of_mem_stableNormCone {γ γ' : ℝ} (hprod : γ * γ' < 1)
    {v : Es × Eu} (hu : v ∈ unstableNormCone Es Eu γ) (hs : v ∈ stableNormCone Es Eu γ') :
    v = 0 := by
  rw [mem_unstableNormCone_iff] at hu; rw [mem_stableNormCone_iff] at hs
  rcases lt_or_ge γ 0 with hγ | hγ
  · have hy : v.2 = 0 := norm_le_zero_iff.mp (by nlinarith [norm_nonneg v.1, norm_nonneg v.2])
    exact Prod.ext (norm_le_zero_iff.mp (by simpa [hy] using hu)) hy
  · have h1 : ‖v.1‖ ≤ γ * (γ' * ‖v.1‖) := hu.trans (mul_le_mul_of_nonneg_left hs hγ)
    have hx : v.1 = 0 := norm_le_zero_iff.mp (by nlinarith [norm_nonneg v.1])
    exact Prod.ext hx (norm_le_zero_iff.mp (by simpa [hx] using hs))

/-- **Cone transversality**: when $\gamma \gamma' < 1$ (in particular when $\gamma, \gamma' \ge 0$
and $\gamma \gamma' < 1$), $\mathcal{C}^u_\gamma(E_s, E_u) \cap \mathcal{C}^s_{\gamma'}(E_s, E_u) =
\{0\}$. -/
theorem unstableNormCone_inter_stableNormCone_eq_singleton_zero {γ γ' : ℝ} (hprod : γ * γ' < 1) :
    unstableNormCone Es Eu γ ∩ stableNormCone Es Eu γ' = {0} :=
  Subset.antisymm (fun _ ⟨hu, hs⟩ ↦ mem_singleton_iff.mpr
    (eq_zero_of_mem_unstableNormCone_of_mem_stableNormCone hprod hu hs))
    (singleton_subset_iff.mpr ⟨zero_mem_unstableNormCone γ, zero_mem_stableNormCone γ'⟩)
end Transversality
end SplitNormCones

/-! ### Unstable and stable Lipschitz graphs and transverse graph intersection -/

section LipschitzGraphs
section GraphSets
variable {Es Eu : Type*}
/-- The unstable graph $\Gamma^u(\sigma) = \{(x, y) \in E_s \times E_u \mid x = \sigma(y)\}$. -/
def unstableLipGraph (σ : Eu → Es) : Set (Es × Eu) := {z | z.1 = σ z.2}

lemma unstableLipGraph_def (σ : Eu → Es) : unstableLipGraph σ = {z | z.1 = σ z.2} := rfl

@[simp, grind =] lemma mem_unstableLipGraph_iff {σ : Eu → Es} {z : Es × Eu} :
    z ∈ unstableLipGraph σ ↔ z.1 = σ z.2 := Iff.rfl

lemma mk_mem_unstableLipGraph_self (σ : Eu → Es) (y : Eu) : (σ y, y) ∈ unstableLipGraph σ := rfl

/-- Parameterized range characterization $\Gamma^u(\sigma) = \{(\sigma(y), y) \mid y \in E_u\}$. -/
theorem unstableLipGraph_eq_range (σ : Eu → Es) : unstableLipGraph σ = range fun y ↦ (σ y, y) :=
  Set.ext fun ⟨_, _⟩ ↦ by simp [eq_comm]

@[simp] lemma unstableLipGraph_inj {σ₁ σ₂ : Eu → Es} :
    unstableLipGraph σ₁ = unstableLipGraph σ₂ ↔ σ₁ = σ₂ :=
  ⟨fun h ↦ funext fun y ↦ mem_unstableLipGraph_iff.mp (h ▸ rfl : (σ₁ y, y) ∈ unstableLipGraph σ₂),
    fun h ↦ h ▸ rfl⟩

/-- The stable graph $\Gamma^s(\tau) = \{(x, y) \in E_s \times E_u \mid y = \tau(x)\}$. -/
def stableLipGraph (τ : Es → Eu) : Set (Es × Eu) := {z | z.2 = τ z.1}

lemma stableLipGraph_def (τ : Es → Eu) : stableLipGraph τ = {z | z.2 = τ z.1} := rfl

@[simp, grind =] lemma mem_stableLipGraph_iff {τ : Es → Eu} {z : Es × Eu} :
    z ∈ stableLipGraph τ ↔ z.2 = τ z.1 := Iff.rfl

/-- Parameterized range characterization $\Gamma^s(\tau) = \{(x, \tau(x)) \mid x \in E_s\}$. -/
theorem stableLipGraph_eq_range (τ : Es → Eu) : stableLipGraph τ = range fun x ↦ (x, τ x) :=
  Set.ext fun ⟨_, _⟩ ↦ by simp [eq_comm]

@[simp] lemma stableLipGraph_inj {τ₁ τ₂ : Es → Eu} :
    stableLipGraph τ₁ = stableLipGraph τ₂ ↔ τ₁ = τ₂ :=
  ⟨fun h ↦ funext fun x ↦ mem_stableLipGraph_iff.mp (h ▸ rfl : (x, τ₁ x) ∈ stableLipGraph τ₂),
    fun h ↦ h ▸ rfl⟩
end GraphSets

section GraphTopology
variable {Es Eu : Type*} [TopologicalSpace Es] [TopologicalSpace Eu]
/-- Canonical coordinate homeomorphism $E_u \simeq_t \Gamma^u(\sigma)$ for continuous $\sigma$. -/
def unstableLipGraphHomeomorph {σ : Eu → Es} (hσ : Continuous σ) : Eu ≃ₜ unstableLipGraph σ :=
  { toFun := fun y ↦ ⟨(σ y, y), rfl⟩, invFun := fun z ↦ z.val.2, left_inv := fun _ ↦ rfl
    right_inv := fun z ↦ Subtype.ext (Prod.ext z.property.symm rfl)
    continuous_toFun := (hσ.prodMk continuous_id).subtype_mk fun _ ↦ rfl
    continuous_invFun := continuous_snd.comp continuous_subtypeVal }

lemma unstableLipGraphHomeomorph_def {σ : Eu → Es} (hσ : Continuous σ) :
    unstableLipGraphHomeomorph hσ =
      { toFun := fun y ↦ ⟨(σ y, y), rfl⟩, invFun := fun z ↦ z.val.2, left_inv := fun _ ↦ rfl
        right_inv := fun z ↦ Subtype.ext (Prod.ext z.property.symm rfl)
        continuous_toFun := (hσ.prodMk continuous_id).subtype_mk fun _ ↦ rfl
        continuous_invFun := continuous_snd.comp continuous_subtypeVal } := rfl

@[simp, grind =] lemma coe_unstableLipGraphHomeomorph_apply {σ : Eu → Es} (hσ : Continuous σ)
    (y : Eu) : (unstableLipGraphHomeomorph hσ y : Es × Eu) = (σ y, y) := rfl

@[simp, grind =] lemma unstableLipGraphHomeomorph_symm_apply {σ : Eu → Es} (hσ : Continuous σ)
    (z : unstableLipGraph σ) : (unstableLipGraphHomeomorph hσ).symm z = z.val.2 := rfl

/-- Canonical coordinate homeomorphism $E_s \simeq_t \Gamma^s(\tau)$ for continuous $\tau$. -/
def stableLipGraphHomeomorph {τ : Es → Eu} (hτ : Continuous τ) : Es ≃ₜ stableLipGraph τ :=
  { toFun := fun x ↦ ⟨(x, τ x), rfl⟩, invFun := fun z ↦ z.val.1, left_inv := fun _ ↦ rfl
    right_inv := fun z ↦ Subtype.ext (Prod.ext rfl z.property.symm)
    continuous_toFun := (continuous_id.prodMk hτ).subtype_mk fun _ ↦ rfl
    continuous_invFun := continuous_fst.comp continuous_subtypeVal }

lemma stableLipGraphHomeomorph_def {τ : Es → Eu} (hτ : Continuous τ) :
    stableLipGraphHomeomorph hτ =
      { toFun := fun x ↦ ⟨(x, τ x), rfl⟩, invFun := fun z ↦ z.val.1, left_inv := fun _ ↦ rfl
        right_inv := fun z ↦ Subtype.ext (Prod.ext rfl z.property.symm)
        continuous_toFun := (continuous_id.prodMk hτ).subtype_mk fun _ ↦ rfl
        continuous_invFun := continuous_fst.comp continuous_subtypeVal } := rfl

@[simp, grind =] lemma coe_stableLipGraphHomeomorph_apply {τ : Es → Eu} (hτ : Continuous τ)
    (x : Es) : (stableLipGraphHomeomorph hτ x : Es × Eu) = (x, τ x) := rfl

@[simp, grind =] lemma stableLipGraphHomeomorph_symm_apply {τ : Es → Eu} (hτ : Continuous τ)
    (z : stableLipGraph τ) : (stableLipGraphHomeomorph hτ).symm z = z.val.1 := rfl
end GraphTopology

section SlopeCharacterization
variable {Es Eu : Type*}
/-- If $\sigma : E_u \to E_s$ is $K$-Lipschitz with $K \le 1$, $y \mapsto (\sigma(y), y)$ is
$1$-Lipschitz under the product supremum pseudometric. -/
theorem lipschitzWith_one_unstableGraphMk [PseudoMetricSpace Es] [PseudoMetricSpace Eu] {K : ℝ≥0}
    {σ : Eu → Es} (hσ : LipschitzWith K σ) (hK : (K : ℝ) ≤ 1) :
    LipschitzWith 1 (fun y ↦ (σ y, y)) :=
  lipschitzWith_iff_dist_le_mul.mpr fun y₁ y₂ ↦ by
    rw [Prod.dist_eq, NNReal.coe_one, one_mul]
    exact max_le ((hσ.dist_le_mul y₁ y₂).trans
      ((mul_le_mul_of_nonneg_right hK dist_nonneg).trans_eq (one_mul _))) le_rfl

/-- **Unstable cone characterization of Lipschitz maps**: $\sigma : E_u \to E_s$ is $K$-Lipschitz
iff $z_1 - z_2 \in \mathcal{C}^u_K(E_s, E_u)$ for all $z_1, z_2 \in \Gamma^u(\sigma)$. -/
theorem lipschitzWith_iff_sub_mem_unstableNormCone [SeminormedAddCommGroup Es]
    [SeminormedAddCommGroup Eu] {K : ℝ≥0} {σ : Eu → Es} :
    LipschitzWith K σ ↔ ∀ z₁ ∈ unstableLipGraph σ, ∀ z₂ ∈ unstableLipGraph σ,
      z₁ - z₂ ∈ unstableNormCone Es Eu K := by
  rw [lipschitzWith_iff_dist_le_mul]; refine ⟨?_, fun h y₁ y₂ ↦ ?_⟩
  · rintro hσ ⟨x₁, y₁⟩ hz₁ ⟨x₂, y₂⟩ hz₂; change x₁ = σ y₁ at hz₁; change x₂ = σ y₂ at hz₂
    subst hz₁ hz₂; simpa only [mem_unstableNormCone_iff, Prod.fst_sub, Prod.snd_sub,
      ← dist_eq_norm] using hσ y₁ y₂
  · simpa only [mem_unstableNormCone_iff, Prod.fst_sub, Prod.snd_sub, ← dist_eq_norm] using
      h (σ y₁, y₁) rfl (σ y₂, y₂) rfl

/-- **Stable cone characterization of Lipschitz maps**: $\tau : E_s \to E_u$ is $K$-Lipschitz iff
$z_1 - z_2 \in \mathcal{C}^s_K(E_s, E_u)$ for all $z_1, z_2 \in \Gamma^s(\tau)$. -/
theorem lipschitzWith_iff_sub_mem_stableNormCone [SeminormedAddCommGroup Es]
    [SeminormedAddCommGroup Eu] {K : ℝ≥0} {τ : Es → Eu} :
    LipschitzWith K τ ↔ ∀ z₁ ∈ stableLipGraph τ, ∀ z₂ ∈ stableLipGraph τ,
      z₁ - z₂ ∈ stableNormCone Es Eu K := by
  rw [lipschitzWith_iff_dist_le_mul]; refine ⟨?_, fun h x₁ x₂ ↦ ?_⟩
  · rintro hτ ⟨x₁, y₁⟩ hz₁ ⟨x₂, y₂⟩ hz₂; change y₁ = τ x₁ at hz₁; change y₂ = τ x₂ at hz₂
    subst hz₁ hz₂; simpa only [mem_stableNormCone_iff, Prod.fst_sub, Prod.snd_sub,
      ← dist_eq_norm] using hτ x₁ x₂
  · simpa only [mem_stableNormCone_iff, Prod.fst_sub, Prod.snd_sub, ← dist_eq_norm] using
      h (x₁, τ x₁) rfl (x₂, τ x₂) rfl
end SlopeCharacterization

section TransverseGraphIntersection
variable {Es Eu : Type*} [PseudoMetricSpace Es] [MetricSpace Eu] [Nonempty Eu] [CompleteSpace Eu]
  {K₁ K₂ : ℝ≥0} {σ : Eu → Es} {τ : Es → Eu}
  (hσ : LipschitzWith K₁ σ) (hτ : LipschitzWith K₂ τ) (hK : (K₁ : ℝ) * K₂ < 1)
include hσ hτ hK
/-- The unique transverse intersection point of $\Gamma^u(\sigma)$ and $\Gamma^s(\tau)$ when
$K_1 K_2 < 1$. -/
noncomputable def transverseGraphInter : Es × Eu :=
  let hc : ContractingWith (K₂ * K₁) (τ ∘ σ) :=
    ⟨NNReal.coe_lt_coe.mp (by push_cast; linarith), hτ.comp hσ⟩
  let y := hc.fixedPoint (τ ∘ σ); (σ y, y)

lemma transverseGraphInter_def : transverseGraphInter hσ hτ hK =
    let hc : ContractingWith (K₂ * K₁) (τ ∘ σ) :=
      ⟨NNReal.coe_lt_coe.mp (by push_cast; linarith), hτ.comp hσ⟩
    (σ (hc.fixedPoint (τ ∘ σ)), hc.fixedPoint (τ ∘ σ)) := rfl

@[simp] lemma fst_transverseGraphInter :
    (transverseGraphInter hσ hτ hK).1 = σ (transverseGraphInter hσ hτ hK).2 := rfl

lemma transverseGraphInter_mem_inter :
    transverseGraphInter hσ hτ hK ∈ unstableLipGraph σ ∩ stableLipGraph τ :=
  let hc : ContractingWith (K₂ * K₁) (τ ∘ σ) :=
    ⟨NNReal.coe_lt_coe.mp (by push_cast; linarith), hτ.comp hσ⟩
  ⟨rfl, hc.fixedPoint_isFixedPt.symm⟩

/-- Pointwise characterization of $\Gamma^u(\sigma) \cap \Gamma^s(\tau)$ when $K_1 K_2 < 1$. -/
theorem mem_inter_unstableLipGraph_stableLipGraph_iff {z : Es × Eu} :
    z ∈ unstableLipGraph σ ∩ stableLipGraph τ ↔ z = transverseGraphInter hσ hτ hK := by
  refine ⟨fun ⟨hu, hs⟩ ↦ ?_, fun hz ↦ hz ▸ transverseGraphInter_mem_inter hσ hτ hK⟩
  rw [mem_unstableLipGraph_iff] at hu; rw [mem_stableLipGraph_iff, hu] at hs
  let hc : ContractingWith (K₂ * K₁) (τ ∘ σ) :=
    ⟨NNReal.coe_lt_coe.mp (by push_cast; linarith), hτ.comp hσ⟩
  have hy : z.2 = (transverseGraphInter hσ hτ hK).2 := hc.fixedPoint_unique hs.symm
  exact Prod.ext (by rw [hu, hy, fst_transverseGraphInter]) hy

/-- Singleton characterization of $\Gamma^u(\sigma) \cap \Gamma^s(\tau)$ when $K_1 K_2 < 1$. -/
theorem unstableLipGraph_inter_stableLipGraph_eq_singleton :
    unstableLipGraph σ ∩ stableLipGraph τ = {transverseGraphInter hσ hτ hK} :=
  Set.ext fun _ ↦ mem_inter_unstableLipGraph_stableLipGraph_iff hσ hτ hK

/-- **Unique transverse intersection of Lipschitz graphs**: if $\sigma : E_u \to E_s$ is
$K_1$-Lipschitz, $\tau : E_s \to E_u$ is $K_2$-Lipschitz, $E_u$ is a nonempty complete metric
space, and $K_1 K_2 < 1$, then $\Gamma^u(\sigma) \cap \Gamma^s(\tau)$ contains a unique point. -/
theorem existsUnique_mem_unstableLipGraph_inter_stableLipGraph :
    ∃! z : Es × Eu, z ∈ unstableLipGraph σ ∩ stableLipGraph τ :=
  ⟨transverseGraphInter hσ hτ hK, transverseGraphInter_mem_inter hσ hτ hK,
    fun _ hz ↦ (mem_inter_unstableLipGraph_stableLipGraph_iff hσ hτ hK).mp hz⟩
end TransverseGraphIntersection
end LipschitzGraphs

/-! ### Uniform unstable cone expansion and block-perturbation cone criterion -/

section ConeExpansionAndBlockPerturbations
section ConeExpansionDefs
variable {Es Eu : Type*} [SeminormedAddCommGroup Es] [SeminormedAddCommGroup Eu]
/-- A self-map $F : E_s \times E_u \to E_s \times E_u$ satisfies *uniform unstable cone expansion*
with $(\gamma, \mu)$ ($\gamma > 0$, $\mu > 1$) if $z_1 - z_2 \in \mathcal{C}^u_\gamma$ implies
$F(z_1) - F(z_2) \in \mathcal{C}^u_\gamma$ and $\|F_u(z_1) - F_u(z_2)\| \ge \mu \|y_1 - y_2\|$. -/
def HasUnstableConeExpansion (γ μ : ℝ) (F : Es × Eu → Es × Eu) : Prop :=
  0 < γ ∧ 1 < μ ∧ ∀ z₁ z₂ : Es × Eu, z₁ - z₂ ∈ unstableNormCone Es Eu γ →
    F z₁ - F z₂ ∈ unstableNormCone Es Eu γ ∧ μ * ‖z₁.2 - z₂.2‖ ≤ ‖(F z₁).2 - (F z₂).2‖

lemma hasUnstableConeExpansion_def (γ μ : ℝ) (F : Es × Eu → Es × Eu) :
    HasUnstableConeExpansion γ μ F =
      (0 < γ ∧ 1 < μ ∧ ∀ z₁ z₂ : Es × Eu, z₁ - z₂ ∈ unstableNormCone Es Eu γ →
        F z₁ - F z₂ ∈ unstableNormCone Es Eu γ ∧ μ * ‖z₁.2 - z₂.2‖ ≤ ‖(F z₁).2 - (F z₂).2‖) := rfl

@[simp, grind =] lemma hasUnstableConeExpansion_iff {γ μ : ℝ} {F : Es × Eu → Es × Eu} :
    HasUnstableConeExpansion γ μ F ↔
      0 < γ ∧ 1 < μ ∧ ∀ z₁ z₂ : Es × Eu, z₁ - z₂ ∈ unstableNormCone Es Eu γ →
        F z₁ - F z₂ ∈ unstableNormCone Es Eu γ ∧ μ * ‖z₁.2 - z₂.2‖ ≤ ‖(F z₁).2 - (F z₂).2‖ :=
  Iff.rfl

namespace HasUnstableConeExpansion
variable {γ μ μ₁ μ₂ : ℝ} {F F₁ F₂ : Es × Eu → Es × Eu}
lemma pos_aperture (h : HasUnstableConeExpansion γ μ F) : 0 < γ := h.1

lemma one_lt_rate (h : HasUnstableConeExpansion γ μ F) : 1 < μ := h.2.1

lemma sub_mem_unstableNormCone (h : HasUnstableConeExpansion γ μ F) {z₁ z₂ : Es × Eu}
    (hz : z₁ - z₂ ∈ unstableNormCone Es Eu γ) :
    F z₁ - F z₂ ∈ unstableNormCone Es Eu γ := (h.2.2 z₁ z₂ hz).1

lemma mul_norm_snd_sub_le (h : HasUnstableConeExpansion γ μ F) {z₁ z₂ : Es × Eu}
    (hz : z₁ - z₂ ∈ unstableNormCone Es Eu γ) :
    μ * ‖z₁.2 - z₂.2‖ ≤ ‖(F z₁).2 - (F z₂).2‖ := (h.2.2 z₁ z₂ hz).2

/-- **Composition closure of uniform unstable cone expansion** with product rate $\mu_1 \mu_2$. -/
theorem comp (h₁ : HasUnstableConeExpansion γ μ₁ F₁) (h₂ : HasUnstableConeExpansion γ μ₂ F₂) :
    HasUnstableConeExpansion γ (μ₁ * μ₂) (F₁ ∘ F₂) := by
  refine ⟨h₁.1, by nlinarith [h₁.one_lt_rate, h₂.one_lt_rate], fun z₁ z₂ hz ↦ ?_⟩
  have hz₂ := h₂.sub_mem_unstableNormCone hz
  exact ⟨h₁.sub_mem_unstableNormCone hz₂, (mul_assoc μ₁ μ₂ _).trans_le <|
    (mul_le_mul_of_nonneg_left (h₂.mul_norm_snd_sub_le hz)
      (zero_lt_one.trans h₁.one_lt_rate).le).trans (h₁.mul_norm_snd_sub_le hz₂)⟩
end HasUnstableConeExpansion
end ConeExpansionDefs

section BlockPerturbedMap
variable {Es Eu : Type*}
/-- Split block-perturbed map $F(x, y) = (A_s x + N_s(x, y), A_u y + N_u(x, y))$. -/
def blockPerturbedMap [Add Es] [Add Eu] (As : Es → Es) (Au : Eu → Eu)
    (N : Es × Eu → Es × Eu) (z : Es × Eu) : Es × Eu := (As z.1 + (N z).1, Au z.2 + (N z).2)

lemma blockPerturbedMap_def [Add Es] [Add Eu] (As : Es → Es) (Au : Eu → Eu)
    (N : Es × Eu → Es × Eu) :
    blockPerturbedMap As Au N = fun z ↦ (As z.1 + (N z).1, Au z.2 + (N z).2) := rfl

@[simp, grind =] lemma blockPerturbedMap_apply [Add Es] [Add Eu] (As : Es → Es) (Au : Eu → Eu)
    (N : Es × Eu → Es × Eu) (z : Es × Eu) :
    blockPerturbedMap As Au N z = (As z.1 + (N z).1, Au z.2 + (N z).2) := rfl
end BlockPerturbedMap

section BlockConeCriterion
variable {Es Eu : Type*} [SeminormedAddCommGroup Es] [NormedSpace ℝ Es] [SeminormedAddCommGroup Eu]
private lemma norm_clm_add_fst_sub_le {Z : Type*} [PseudoMetricSpace Z] {As : Es →L[ℝ] Es}
    {N : Z → Es × Eu} {α : ℝ} {ε : ℝ≥0} (hAs : ‖As‖ ≤ α) (hN : LipschitzWith ε N) (u₁ u₂ : Es)
    (z₁ z₂ : Z) :
    ‖(As u₁ + (N z₁).1) - (As u₂ + (N z₂).1)‖ ≤ α * ‖u₁ - u₂‖ + (ε : ℝ) * dist z₁ z₂ := by
  have hsplit : (As u₁ + (N z₁).1) - (As u₂ + (N z₂).1) = As (u₁ - u₂) + ((N z₁).1 - (N z₂).1) := by
    rw [map_sub]; abel
  have h1 := (As.le_opNorm (u₁ - u₂)).trans (mul_le_mul_of_nonneg_right hAs (norm_nonneg _))
  have h2 : ‖(N z₁).1 - (N z₂).1‖ ≤ (ε : ℝ) * dist z₁ z₂ :=
    (norm_fst_le (N z₁ - N z₂)).trans (dist_eq_norm (N z₁) _ ▸ hN.dist_le_mul z₁ z₂)
  exact hsplit ▸ (norm_add_le _ _).trans (add_le_add h1 h2)

/-- If $A_u : E_u \simeq_L E_u$ satisfies $\|A_u^{-1}\| \le \beta^{-1}$ ($\beta > 0$), then
$\|A_u y\| \ge \beta \|y\|$ for all $y \in E_u$. -/
theorem mul_norm_le_apply_of_norm_symm_le [NormedSpace ℝ Eu] {Au : Eu ≃L[ℝ] Eu} {β : ℝ}
    (hβ : 0 < β) (hAu : ‖(Au.symm : Eu →L[ℝ] Eu)‖ ≤ β⁻¹) (y : Eu) : β * ‖y‖ ≤ ‖Au y‖ := by
  have hy : ‖y‖ ≤ β⁻¹ * ‖Au y‖ := (show ‖y‖ = ‖Au.symm (Au y)‖ by simp).trans_le <|
    ((Au.symm : Eu →L[ℝ] Eu).le_opNorm (Au y)).trans
      (mul_le_mul_of_nonneg_right hAu (norm_nonneg (Au y)))
  exact (mul_le_mul_of_nonneg_left hy hβ.le).trans_eq (mul_inv_cancel_left₀ hβ.ne' ‖Au y‖)

section NonlinearAu
variable {As : Es →L[ℝ] Es} {Au : Eu → Eu} {N : Es × Eu → Es × Eu} {α β γ : ℝ} {ε : ℝ≥0}
private lemma blockPerturbedMap_diff_estimates (hAs : ‖As‖ ≤ α)
    (hAu : ∀ y₁ y₂ : Eu, β * ‖y₁ - y₂‖ ≤ ‖Au y₁ - Au y₂‖) (hN : LipschitzWith ε N)
    (hγ1 : γ ≤ 1) {z₁ z₂ : Es × Eu} (hz : z₁ - z₂ ∈ unstableNormCone Es Eu γ) :
    ‖(blockPerturbedMap As Au N z₁).1 - (blockPerturbedMap As Au N z₂).1‖ ≤
      (α * γ + (ε : ℝ)) * ‖z₁.2 - z₂.2‖ ∧
    (β - (ε : ℝ)) * ‖z₁.2 - z₂.2‖ ≤
      ‖(blockPerturbedMap As Au N z₁).2 - (blockPerturbedMap As Au N z₂).2‖ := by
  have hdist : dist z₁ z₂ = ‖z₁.2 - z₂.2‖ := by
    rw [dist_eq_norm, norm_eq_norm_snd_of_mem_unstableNormCone hγ1 hz, Prod.snd_sub]
  refine ⟨?_, ?_⟩
  · have h1 := norm_clm_add_fst_sub_le hAs hN z₁.1 z₂.1 z₁ z₂
    have hz' : ‖z₁.1 - z₂.1‖ ≤ γ * ‖z₁.2 - z₂.2‖ := hz
    dsimp only [blockPerturbedMap_apply]; rw [hdist] at h1
    linarith [mul_le_mul_of_nonneg_left hz' ((norm_nonneg As).trans hAs)]
  · have hN₂ : ‖(N z₁).2 - (N z₂).2‖ ≤ (ε : ℝ) * ‖z₁.2 - z₂.2‖ :=
      (norm_snd_le (N z₁ - N z₂)).trans
        ((dist_eq_norm (N z₁) _ ▸ hN.dist_le_mul z₁ z₂).trans_eq (by rw [hdist]))
    have hsnd : Au z₁.2 - Au z₂.2 =
        ((blockPerturbedMap As Au N z₁).2 - (blockPerturbedMap As Au N z₂).2) -
          ((N z₁).2 - (N z₂).2) := by simp only [blockPerturbedMap_apply]; abel
    linarith [hAu z₁.2 z₂.2, hsnd ▸ norm_sub_le
      ((blockPerturbedMap As Au N z₁).2 - (blockPerturbedMap As Au N z₂).2) ((N z₁).2 - (N z₂).2)]

/-- **Sharp cone contraction of block perturbations**: for $\gamma \in [0, 1]$ and $\beta >
\varepsilon$, $F(x, y) = (A_s x + N_s(x, y), A_u y + N_u(x, y))$ maps
$\mathcal{C}^u_\gamma$-differences into $\mathcal{C}^u_{(\alpha \gamma + \varepsilon)/(\beta -
\varepsilon)}$. -/
theorem sub_mem_unstableNormCone_div_blockPerturbedMap (hAs : ‖As‖ ≤ α)
    (hAu : ∀ y₁ y₂ : Eu, β * ‖y₁ - y₂‖ ≤ ‖Au y₁ - Au y₂‖) (hN : LipschitzWith ε N)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hεβ : (ε : ℝ) < β) {z₁ z₂ : Es × Eu}
    (hz : z₁ - z₂ ∈ unstableNormCone Es Eu γ) :
    blockPerturbedMap As Au N z₁ - blockPerturbedMap As Au N z₂ ∈
      unstableNormCone Es Eu ((α * γ + (ε : ℝ)) / (β - (ε : ℝ))) := by
  have hμ_pos : 0 < β - (ε : ℝ) := sub_pos.mpr hεβ
  rcases blockPerturbedMap_diff_estimates hAs hAu hN hγ1 hz with ⟨hfst, hsnd⟩
  rw [mem_unstableNormCone_iff, Prod.fst_sub, Prod.snd_sub]
  have hnonneg : 0 ≤ (α * γ + (ε : ℝ)) / (β - (ε : ℝ)) :=
    div_nonneg (add_nonneg (mul_nonneg ((norm_nonneg As).trans hAs) hγ0) ε.coe_nonneg) hμ_pos.le
  exact hfst.trans <| (show (α * γ + (ε : ℝ)) * ‖z₁.2 - z₂.2‖ =
      (α * γ + (ε : ℝ)) / (β - (ε : ℝ)) * ((β - (ε : ℝ)) * ‖z₁.2 - z₂.2‖) by
        rw [← mul_assoc, div_mul_cancel₀ _ hμ_pos.ne']).trans_le
    (mul_le_mul_of_nonneg_left hsnd hnonneg)

/-- **Block-perturbation unstable cone expansion criterion**: if $\|A_s\| \le \alpha$,
$\|A_u y_1 - A_u y_2\| \ge \beta \|y_1 - y_2\|$, $N$ is $\varepsilon$-Lipschitz, $\gamma \in
(0, 1]$, $\beta - \varepsilon > 1$, and $\alpha \gamma + \varepsilon \le \gamma(\beta -
\varepsilon)$, then $F$ satisfies uniform unstable cone expansion with $(\gamma, \beta -
\varepsilon)$. -/
theorem hasUnstableConeExpansion_blockPerturbedMap (hAs : ‖As‖ ≤ α)
    (hAu : ∀ y₁ y₂ : Eu, β * ‖y₁ - y₂‖ ≤ ‖Au y₁ - Au y₂‖) (hN : LipschitzWith ε N)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hμ : 1 < β - (ε : ℝ))
    (hcone : α * γ + (ε : ℝ) ≤ γ * (β - (ε : ℝ))) :
    HasUnstableConeExpansion γ (β - (ε : ℝ)) (blockPerturbedMap As Au N) :=
by
  have hμ_pos : 0 < β - (ε : ℝ) := zero_lt_one.trans hμ
  exact ⟨hγ0, hμ, fun z₁ z₂ hz ↦ ⟨unstableNormCone_mono ((div_le_iff₀ hμ_pos).mpr hcone)
    (sub_mem_unstableNormCone_div_blockPerturbedMap hAs hAu hN hγ0.le hγ1 (sub_pos.mp hμ_pos) hz),
    (blockPerturbedMap_diff_estimates hAs hAu hN hγ1 hz).2⟩⟩
end NonlinearAu

/-- Specialization of the block-perturbation cone criterion to any additive homomorphism (in
particular any linear or continuous linear map) $A_u : E_u \to E_u$ satisfying
$\|A_u y\| \ge \beta \|y\|$ for all $y \in E_u$. -/
theorem hasUnstableConeExpansion_blockPerturbedMap_addMonoidHom {Fu : Type*} [FunLike Fu Eu Eu]
    [AddMonoidHomClass Fu Eu Eu] {As : Es →L[ℝ] Es} {Au : Fu} {N : Es × Eu → Es × Eu}
    {α β γ : ℝ} {ε : ℝ≥0} (hAs : ‖As‖ ≤ α) (hAu : ∀ y : Eu, β * ‖y‖ ≤ ‖Au y‖)
    (hN : LipschitzWith ε N) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hμ : 1 < β - (ε : ℝ))
    (hcone : α * γ + (ε : ℝ) ≤ γ * (β - (ε : ℝ))) :
    HasUnstableConeExpansion γ (β - (ε : ℝ)) (blockPerturbedMap As Au N) ∧
      ∀ z₁ z₂ : Es × Eu, z₁ - z₂ ∈ unstableNormCone Es Eu γ →
        blockPerturbedMap As Au N z₁ - blockPerturbedMap As Au N z₂ ∈
          unstableNormCone Es Eu ((α * γ + (ε : ℝ)) / (β - (ε : ℝ))) := by
  have hAu_sub : ∀ y₁ y₂ : Eu, β * ‖y₁ - y₂‖ ≤ ‖Au y₁ - Au y₂‖ := fun y₁ y₂ ↦ by
    rw [← map_sub]; exact hAu (y₁ - y₂)
  exact ⟨hasUnstableConeExpansion_blockPerturbedMap hAs hAu_sub hN hγ0 hγ1 hμ hcone,
    fun z₁ z₂ hz ↦ sub_mem_unstableNormCone_div_blockPerturbedMap hAs hAu_sub hN hγ0.le hγ1
      (sub_pos.mp (zero_lt_one.trans hμ)) hz⟩
end BlockConeCriterion
end ConeExpansionAndBlockPerturbations

/-! ### Closed Lipschitz graph space and the Hadamard–Perron graph transform -/

section HadamardPerronGraphTransform
section BoundedGraphSpace
variable (Es Eu : Type*) [SeminormedAddCommGroup Es] [SeminormedAddCommGroup Eu]
/-- The closed space $\mathcal{G}_\gamma = \{\sigma \in C_b(E_u, E_s) \mid \sigma\text{ is }
\gamma\text{-Lipschitz}\}$ of bounded $\gamma$-Lipschitz unstable graphs. -/
def boundedUnstableGraphSet (γ : ℝ≥0) : Set (Eu →ᵇ Es) := {σ : Eu →ᵇ Es | LipschitzWith γ ⇑σ}

lemma boundedUnstableGraphSet_def (γ : ℝ≥0) :
    boundedUnstableGraphSet Es Eu γ = {σ : Eu →ᵇ Es | LipschitzWith γ ⇑σ} := rfl
end BoundedGraphSpace

section BoundedGraphSpaceLemmas
variable {Es Eu : Type*} [SeminormedAddCommGroup Es] [SeminormedAddCommGroup Eu]
@[simp, grind =] lemma mem_boundedUnstableGraphSet_iff {γ : ℝ≥0} {σ : Eu →ᵇ Es} :
    σ ∈ boundedUnstableGraphSet Es Eu γ ↔ LipschitzWith γ ⇑σ := Iff.rfl

/-- The zero bounded continuous map belongs to $\mathcal{G}_\gamma$ for every $\gamma \ge 0$. -/
theorem zero_mem_boundedUnstableGraphSet (γ : ℝ≥0) :
    (0 : Eu →ᵇ Es) ∈ boundedUnstableGraphSet Es Eu γ :=
  lipschitzWith_iff_dist_le_mul.mpr fun _ _ ↦ by simp only [zero_apply, dist_self]; positivity

/-- Nonemptiness instance on the subtype `Dynamics.boundedUnstableGraphSet`. -/
instance instNonemptyBoundedUnstableGraphSet (γ : ℝ≥0) :
    Nonempty (boundedUnstableGraphSet Es Eu γ) := ⟨⟨0, zero_mem_boundedUnstableGraphSet γ⟩⟩

/-- The bounded $\gamma$-Lipschitz graph space $\mathcal{G}_\gamma$ is closed in $C_b(E_u, E_s)$. -/
theorem isClosed_boundedUnstableGraphSet (γ : ℝ≥0) :
    IsClosed (boundedUnstableGraphSet Es Eu γ) := by
  have h_eq : boundedUnstableGraphSet Es Eu γ =
      ⋂ (y₁ : Eu) (y₂ : Eu), {σ : Eu →ᵇ Es | dist (σ y₁) (σ y₂) ≤ (γ : ℝ) * dist y₁ y₂} := by
    ext σ; simp only [mem_boundedUnstableGraphSet_iff, lipschitzWith_iff_dist_le_mul, mem_iInter,
      mem_ofPred_eq]
  refine h_eq ▸ isClosed_iInter fun y₁ ↦ isClosed_iInter fun y₂ ↦ isClosed_le ?_ continuous_const
  exact (BoundedContinuousFunction.lipschitz_eval_const y₁).continuous.dist
    (BoundedContinuousFunction.lipschitz_eval_const y₂).continuous

/-- When $E_s$ is complete, $\mathcal{G}_\gamma$ is a complete subset of $C_b(E_u, E_s)$. -/
theorem isComplete_boundedUnstableGraphSet [CompleteSpace Es] (γ : ℝ≥0) :
    IsComplete (boundedUnstableGraphSet Es Eu γ) := (isClosed_boundedUnstableGraphSet γ).isComplete

/-- Completeness instance on `Dynamics.boundedUnstableGraphSet` when $E_s$ is complete. -/
instance instCompleteSpaceBoundedUnstableGraphSet [CompleteSpace Es] (γ : ℝ≥0) :
    CompleteSpace (boundedUnstableGraphSet Es Eu γ) :=
  (isClosed_boundedUnstableGraphSet γ).completeSpace_coe
end BoundedGraphSpaceLemmas

section BaseHomeomorph
variable {Es Eu : Type*}
/-- Unstable base map $g_\sigma(y) = A_u y + N_u(\sigma(y), y)$ along $\Gamma^u(\sigma)$. -/
def unstableGraphBaseMap [Add Eu] (Au : Eu → Eu) (N : Es × Eu → Es × Eu) (σ : Eu → Es) (y : Eu) :
    Eu := Au y + (N (σ y, y)).2

lemma unstableGraphBaseMap_def [Add Eu] (Au : Eu → Eu) (N : Es × Eu → Es × Eu) (σ : Eu → Es) :
    unstableGraphBaseMap Au N σ = fun y ↦ Au y + (N (σ y, y)).2 := rfl

@[simp, grind =] lemma unstableGraphBaseMap_apply [Add Eu] (Au : Eu → Eu) (N : Es × Eu → Es × Eu)
    (σ : Eu → Es) (y : Eu) : unstableGraphBaseMap Au N σ y = Au y + (N (σ y, y)).2 := rfl

section NormedBaseInversion
variable [SeminormedAddCommGroup Es] [NormedAddCommGroup Eu]
  {N : Es × Eu → Es × Eu} {σ : Eu → Es} {ε γ : ℝ≥0}
private lemma norm_snd_comp_graphMk_sub_le (hN : LipschitzWith ε N) (hσ : LipschitzWith γ σ)
    (hγ1 : (γ : ℝ) ≤ 1) (y₁ y₂ : Eu) :
    ‖(N (σ y₁, y₁)).2 - (N (σ y₂, y₂)).2‖ ≤ (ε : ℝ) * ‖y₁ - y₂‖ := by
  have hprod : dist (σ y₁, y₁) (σ y₂, y₂) ≤ ‖y₁ - y₂‖ := by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      (lipschitzWith_one_unstableGraphMk hσ hγ1).dist_le_mul y₁ y₂
  exact (norm_snd_le (N (σ y₁, y₁) - N (σ y₂, y₂))).trans
    ((dist_eq_norm (N (σ y₁, y₁)) _ ▸ hN.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left hprod ε.coe_nonneg))

variable [NormedSpace ℝ Eu]
/-- For $\gamma \le 1$, $g_\sigma(y) = A_u y + N_u(\sigma(y), y)$ is
$(\|A_u\| + \varepsilon)$-Lipschitz on $E_u$. -/
theorem lipschitzWith_unstableGraphBaseMap (Au : Eu ≃L[ℝ] Eu) (hN : LipschitzWith ε N)
    (hσ : LipschitzWith γ σ) (hγ1 : (γ : ℝ) ≤ 1) :
    LipschitzWith (‖(Au : Eu →L[ℝ] Eu)‖₊ + ε) (unstableGraphBaseMap Au N σ) :=
  lipschitzWith_iff_dist_le_mul.mpr fun y₁ y₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_add, coe_nnNorm]
    have hsplit : unstableGraphBaseMap Au N σ y₁ - unstableGraphBaseMap Au N σ y₂ =
        Au (y₁ - y₂) + ((N (σ y₁, y₁)).2 - (N (σ y₂, y₂)).2) := by
      simp only [unstableGraphBaseMap_apply, map_sub]; abel
    have h1 : ‖Au (y₁ - y₂)‖ ≤ ‖(Au : Eu →L[ℝ] Eu)‖ * ‖y₁ - y₂‖ :=
      (Au : Eu →L[ℝ] Eu).le_opNorm (y₁ - y₂)
    exact hsplit ▸ (norm_add_le _ _).trans
      (by linarith [norm_snd_comp_graphMk_sub_le hN hσ hγ1 y₁ y₂])

/-- Quantitative expansion lower bound $\|g_\sigma(y_1) - g_\sigma(y_2)\| \ge (\beta - \varepsilon)
\|y_1 - y_2\|$ for $\gamma \le 1$ and $\|A_u^{-1}\| \le \beta^{-1}$ ($\beta > 0$). -/
theorem mul_norm_sub_le_unstableGraphBaseMap {Au : Eu ≃L[ℝ] Eu} {β : ℝ} (hβ : 0 < β)
    (hAu : ‖(Au.symm : Eu →L[ℝ] Eu)‖ ≤ β⁻¹) (hN : LipschitzWith ε N) (hσ : LipschitzWith γ σ)
    (hγ1 : (γ : ℝ) ≤ 1) (y₁ y₂ : Eu) :
    (β - (ε : ℝ)) * ‖y₁ - y₂‖ ≤
      ‖unstableGraphBaseMap Au N σ y₁ - unstableGraphBaseMap Au N σ y₂‖ := by
  have hA_eq : Au (y₁ - y₂) =
      (unstableGraphBaseMap Au N σ y₁ - unstableGraphBaseMap Au N σ y₂) -
        ((N (σ y₁, y₁)).2 - (N (σ y₂, y₂)).2) := by
    simp only [unstableGraphBaseMap_apply, map_sub]; abel
  linarith [mul_norm_le_apply_of_norm_symm_le hβ hAu (y₁ - y₂),
    norm_snd_comp_graphMk_sub_le hN hσ hγ1 y₁ y₂,
    hA_eq ▸ norm_sub_le (unstableGraphBaseMap Au N σ y₁ - unstableGraphBaseMap Au N σ y₂)
      ((N (σ y₁, y₁)).2 - (N (σ y₂, y₂)).2)]

/-- When $\varepsilon < \beta$ and $\gamma \le 1$, $g_\sigma$ is
$(\beta - \varepsilon)^{-1}$-anti-Lipschitz. -/
theorem antilipschitzWith_unstableGraphBaseMap {Au : Eu ≃L[ℝ] Eu} {β : ℝ}
    (hAu : ‖(Au.symm : Eu →L[ℝ] Eu)‖ ≤ β⁻¹) (hN : LipschitzWith ε N) (hσ : LipschitzWith γ σ)
    (hγ1 : (γ : ℝ) ≤ 1) (hεβ : (ε : ℝ) < β) :
    AntilipschitzWith (Real.toNNReal ((β - (ε : ℝ))⁻¹)) (unstableGraphBaseMap Au N σ) :=
  let hpos : 0 < β - (ε : ℝ) := sub_pos.mpr hεβ
  AntilipschitzWith.of_le_mul_dist fun y₁ y₂ ↦ by
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hpos.le), dist_eq_norm, dist_eq_norm]
    exact (inv_mul_cancel_left₀ hpos.ne' ‖y₁ - y₂‖).symm.trans_le (mul_le_mul_of_nonneg_left
      (mul_norm_sub_le_unstableGraphBaseMap (ε.coe_nonneg.trans_lt hεβ) hAu hN hσ hγ1 y₁ y₂)
      (inv_nonneg.mpr hpos.le))

variable [CompleteSpace Eu] {Au : Eu ≃L[ℝ] Eu} {β : ℝ} (hAu : ‖(Au.symm : Eu →L[ℝ] Eu)‖ ≤ β⁻¹)
  (hN : LipschitzWith ε N) (hσ : LipschitzWith γ σ) (hγ1 : (γ : ℝ) ≤ 1) (hεβ : (ε : ℝ) < β)
include hAu hN hσ hγ1 hεβ
/-- On complete $E_u$ with $\|A_u^{-1}\| \le \beta^{-1}$, $\gamma \le 1$, and $\varepsilon < \beta$,
the base map $g_\sigma : E_u \to E_u$ is bijective. -/
theorem bijective_unstableGraphBaseMap : Bijective (unstableGraphBaseMap Au N σ) := by
  have hβ : 0 < β := ε.coe_nonneg.trans_lt hεβ
  refine ⟨(antilipschitzWith_unstableGraphBaseMap hAu hN hσ hγ1 hεβ).injective, fun w ↦ ?_⟩
  have hK_lt : β⁻¹ * (ε : ℝ) < 1 := by rw [inv_mul_lt_iff₀ hβ, mul_one]; exact hεβ
  let K : ℝ≥0 := ⟨β⁻¹ * (ε : ℝ), by positivity⟩
  let Φ : Eu → Eu := fun y ↦ Au.symm (w - (N (σ y, y)).2)
  have hΦ : ContractingWith K Φ :=
    ⟨NNReal.coe_lt_coe.mp hK_lt, lipschitzWith_iff_dist_le_mul.mpr fun y₁ y₂ ↦ by
      dsimp only [Φ, K]; rw [dist_eq_norm, dist_eq_norm, ← map_sub, sub_sub_sub_cancel_left]
      have hN_le : ‖(N (σ y₂, y₂)).2 - (N (σ y₁, y₁)).2‖ ≤ (ε : ℝ) * ‖y₁ - y₂‖ := by
        rw [norm_sub_rev]; exact norm_snd_comp_graphMk_sub_le hN hσ hγ1 y₁ y₂
      exact ((Au.symm : Eu →L[ℝ] Eu).le_opNorm _).trans
        ((mul_le_mul hAu hN_le (norm_nonneg _) (inv_nonneg.mpr hβ.le)).trans_eq
          (mul_assoc _ _ _).symm)⟩
  let y : Eu := hΦ.fixedPoint Φ
  have hfp : Au.symm (w - (N (σ y, y)).2) = y := hΦ.fixedPoint_isFixedPt
  have hy : w - (N (σ y, y)).2 = Au y := by simpa using congr_arg Au hfp
  exact ⟨y, by rw [unstableGraphBaseMap_apply, ← hy, sub_add_cancel]⟩

lemma lipschitzWith_inv_ofBijective_unstableGraphBaseMap :
    LipschitzWith (Real.toNNReal ((β - (ε : ℝ))⁻¹))
      (Equiv.ofBijective (unstableGraphBaseMap Au N σ)
        (bijective_unstableGraphBaseMap hAu hN hσ hγ1 hεβ)).symm := by
  let e := Equiv.ofBijective (unstableGraphBaseMap Au N σ)
    (bijective_unstableGraphBaseMap hAu hN hσ hγ1 hεβ)
  refine lipschitzWith_iff_dist_le_mul.mpr fun w₁ w₂ ↦ ?_
  have hle := (antilipschitzWith_unstableGraphBaseMap hAu hN hσ hγ1 hεβ).le_mul_dist
    (e.symm w₁) (e.symm w₂)
  have hw₁ : unstableGraphBaseMap Au N σ (e.symm w₁) = w₁ := e.apply_symm_apply w₁
  have hw₂ : unstableGraphBaseMap Au N σ (e.symm w₂) = w₂ := e.apply_symm_apply w₂
  rwa [hw₁, hw₂] at hle

/-- **Bi-Lipschitz base homeomorphism** $g_\sigma : E_u \simeq_t E_u$ induced by
$g_\sigma(y) = A_u y + N_u(\sigma(y), y)$ for $\gamma \le 1$ and $\varepsilon < \beta$. -/
noncomputable def unstableGraphBaseHomeomorph : Eu ≃ₜ Eu :=
  { toEquiv := Equiv.ofBijective (unstableGraphBaseMap Au N σ)
      (bijective_unstableGraphBaseMap hAu hN hσ hγ1 hεβ)
    continuous_toFun := (lipschitzWith_unstableGraphBaseMap Au hN hσ hγ1).continuous
    continuous_invFun :=
      (lipschitzWith_inv_ofBijective_unstableGraphBaseMap hAu hN hσ hγ1 hεβ).continuous }

lemma unstableGraphBaseHomeomorph_def : unstableGraphBaseHomeomorph hAu hN hσ hγ1 hεβ =
    { toEquiv := Equiv.ofBijective (unstableGraphBaseMap Au N σ)
        (bijective_unstableGraphBaseMap hAu hN hσ hγ1 hεβ)
      continuous_toFun := (lipschitzWith_unstableGraphBaseMap Au hN hσ hγ1).continuous
      continuous_invFun :=
        (lipschitzWith_inv_ofBijective_unstableGraphBaseMap hAu hN hσ hγ1 hεβ).continuous } := rfl

@[simp, grind =] lemma unstableGraphBaseHomeomorph_apply (y : Eu) :
    unstableGraphBaseHomeomorph hAu hN hσ hγ1 hεβ y = unstableGraphBaseMap Au N σ y := rfl

lemma unstableGraphBaseMap_symm_apply (w : Eu) :
    unstableGraphBaseMap Au N σ ((unstableGraphBaseHomeomorph hAu hN hσ hγ1 hεβ).symm w) = w :=
  (unstableGraphBaseHomeomorph hAu hN hσ hγ1 hεβ).apply_symm_apply w

@[simp] lemma unstableGraphBaseHomeomorph_symm_apply_eq (w : Eu) :
    Au ((unstableGraphBaseHomeomorph hAu hN hσ hγ1 hεβ).symm w) +
      (N (σ ((unstableGraphBaseHomeomorph hAu hN hσ hγ1 hεβ).symm w),
        (unstableGraphBaseHomeomorph hAu hN hσ hγ1 hεβ).symm w)).2 = w :=
  unstableGraphBaseMap_symm_apply hAu hN hσ hγ1 hεβ w

lemma symm_unstableGraphBaseHomeomorph_apply_map (y : Eu) :
    (unstableGraphBaseHomeomorph hAu hN hσ hγ1 hεβ).symm (unstableGraphBaseMap Au N σ y) = y :=
  (unstableGraphBaseHomeomorph hAu hN hσ hγ1 hεβ).symm_apply_apply y

/-- The inverse $g_\sigma^{-1}$ of `unstableGraphBaseHomeomorph` is
$(\beta - \varepsilon)^{-1}$-Lipschitz. -/
theorem lipschitzWith_unstableGraphBaseHomeomorph_symm :
    LipschitzWith (Real.toNNReal ((β - (ε : ℝ))⁻¹))
      (unstableGraphBaseHomeomorph hAu hN hσ hγ1 hεβ).symm :=
  lipschitzWith_inv_ofBijective_unstableGraphBaseMap hAu hN hσ hγ1 hεβ
end NormedBaseInversion
end BaseHomeomorph

section HadamardOperator
variable {Es Eu : Type*} [SeminormedAddCommGroup Es] [NormedAddCommGroup Eu]
private lemma graph_pair_sub_bounds {γ : ℝ≥0} {σ₁ σ₂ : Eu →ᵇ Es} (hσ₁ : LipschitzWith γ ⇑σ₁)
    (hγ1 : (γ : ℝ) ≤ 1) (y₁ y₂ : Eu) :
    ‖σ₁ y₁ - σ₂ y₂‖ ≤ (γ : ℝ) * ‖y₁ - y₂‖ + ‖σ₁ - σ₂‖ ∧
      dist (σ₁ y₁, y₁) (σ₂ y₂, y₂) ≤ ‖y₁ - y₂‖ + ‖σ₁ - σ₂‖ := by
  have hd : σ₁ y₁ - σ₂ y₂ = (σ₁ y₁ - σ₁ y₂) + (σ₁ y₂ - σ₂ y₂) := by abel
  have h1 : ‖σ₁ y₁ - σ₁ y₂‖ ≤ (γ : ℝ) * ‖y₁ - y₂‖ := by
    simpa only [dist_eq_norm] using hσ₁.dist_le_mul y₁ y₂
  have hσ := hd ▸ (norm_add_le _ _).trans (add_le_add h1 ((σ₁ - σ₂).norm_coe_le_norm y₂))
  refine ⟨hσ, ?_⟩; rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  have hγ_le := (mul_le_mul_of_nonneg_right hγ1 (norm_nonneg (y₁ - y₂))).trans_eq (one_mul _)
  exact max_le (by linarith) (by linarith [norm_nonneg (σ₁ - σ₂)])

variable [NormedSpace ℝ Es] {As : Es →L[ℝ] Es} {N : (Es × Eu) →ᵇ (Es × Eu)} {α : ℝ}
lemma norm_unstableHadamardAux_le (hAs : ‖As‖ ≤ α) (σ : Eu →ᵇ Es) (y : Eu) :
    ‖As (σ y) + (N (σ y, y)).1‖ ≤ α * ‖σ‖ + ‖N‖ :=
  (norm_add_le _ _).trans (add_le_add ((As.le_opNorm (σ y)).trans
    (mul_le_mul hAs (σ.norm_coe_le_norm y) (norm_nonneg _) ((norm_nonneg As).trans hAs)))
    ((norm_fst_le (N (σ y, y))).trans (N.norm_coe_le_norm (σ y, y))))

variable [NormedSpace ℝ Eu] [CompleteSpace Eu] {Au : Eu ≃L[ℝ] Eu} {β : ℝ} {ε γ : ℝ≥0}
  (hAs : ‖As‖ ≤ α) (hAu : ‖(Au.symm : Eu →L[ℝ] Eu)‖ ≤ β⁻¹) (hN : LipschitzWith ε ⇑N)
  (hγ1 : (γ : ℝ) ≤ 1) (hεβ : (ε : ℝ) < β)
  (hcone : α * (γ : ℝ) + (ε : ℝ) ≤ (γ : ℝ) * (β - (ε : ℝ)))
include hAs hAu hN hγ1 hεβ hcone
lemma lipschitzWith_unstableHadamardAux {σ : Eu → Es} (hσ : LipschitzWith γ σ) :
    LipschitzWith γ (fun w ↦
      let y := (unstableGraphBaseHomeomorph hAu hN hσ hγ1 hεβ).symm w
      As (σ y) + (N (σ y, y)).1) := by
  have hpos : 0 < β - (ε : ℝ) := sub_pos.mpr hεβ
  refine lipschitzWith_iff_dist_le_mul.mpr fun w₁ w₂ ↦ ?_; rw [dist_eq_norm, dist_eq_norm]
  let y₁ : Eu := (unstableGraphBaseHomeomorph hAu hN hσ hγ1 hεβ).symm w₁
  let y₂ : Eu := (unstableGraphBaseHomeomorph hAu hN hσ hγ1 hεβ).symm w₂
  have hσ_le : ‖σ y₁ - σ y₂‖ ≤ (γ : ℝ) * ‖y₁ - y₂‖ := by
    simpa only [dist_eq_norm] using hσ.dist_le_mul y₁ y₂
  have hprod : dist (σ y₁, y₁) (σ y₂, y₂) ≤ ‖y₁ - y₂‖ := by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      (lipschitzWith_one_unstableGraphMk hσ hγ1).dist_le_mul y₁ y₂
  have hy_bound : ‖(As (σ y₁) + (N (σ y₁, y₁)).1) - (As (σ y₂) + (N (σ y₂, y₂)).1)‖ ≤
      (α * (γ : ℝ) + (ε : ℝ)) * ‖y₁ - y₂‖ :=
    (norm_clm_add_fst_sub_le hAs hN (σ y₁) (σ y₂) (σ y₁, y₁) (σ y₂, y₂)).trans
      (by linarith [mul_le_mul_of_nonneg_left hσ_le ((norm_nonneg As).trans hAs),
        mul_le_mul_of_nonneg_left hprod ε.coe_nonneg])
  have hdiv_le : (α * (γ : ℝ) + (ε : ℝ)) * (β - (ε : ℝ))⁻¹ ≤ (γ : ℝ) := by
    rwa [← div_eq_mul_inv, div_le_iff₀ hpos]
  have hinv_le : ‖y₁ - y₂‖ ≤ (β - (ε : ℝ))⁻¹ * ‖w₁ - w₂‖ := by
    simpa only [dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.mpr hpos.le)] using
      (lipschitzWith_unstableGraphBaseHomeomorph_symm hAu hN hσ hγ1 hεβ).dist_le_mul w₁ w₂
  exact hy_bound.trans <| ((mul_le_mul_of_nonneg_left hinv_le
    (by have := (norm_nonneg As).trans hAs; positivity)).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg (w₁ - w₂)))

/-- **Hadamard graph transform** $\mathcal{T}_F : \mathcal{G}_\gamma \to \mathcal{G}_\gamma$
defined by $(\mathcal{T}_F \sigma)(w) = A_s(\sigma(g_\sigma^{-1}(w))) +
N_s(\sigma(g_\sigma^{-1}(w)), g_\sigma^{-1}(w))$. -/
noncomputable def unstableHadamardTransform (σ : boundedUnstableGraphSet Es Eu γ) :
    boundedUnstableGraphSet Es Eu γ :=
  let hlip := lipschitzWith_unstableHadamardAux hAs hAu hN hγ1 hεβ hcone σ.property
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hlip.continuous (α * ‖σ.val‖ + ‖N‖)
    (fun w ↦ norm_unstableHadamardAux_le hAs σ.val
      ((unstableGraphBaseHomeomorph hAu hN σ.property hγ1 hεβ).symm w)), hlip⟩

lemma unstableHadamardTransform_def (σ : boundedUnstableGraphSet Es Eu γ) :
    (unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone σ : Eu →ᵇ Es) =
      BoundedContinuousFunction.ofNormedAddCommGroup _
        (lipschitzWith_unstableHadamardAux hAs hAu hN hγ1 hεβ hcone σ.property).continuous
        (α * ‖σ.val‖ + ‖N‖) (fun w ↦ norm_unstableHadamardAux_le hAs σ.val
          ((unstableGraphBaseHomeomorph hAu hN σ.property hγ1 hεβ).symm w)) := rfl

@[simp, grind =] lemma unstableHadamardTransform_apply (σ : boundedUnstableGraphSet Es Eu γ)
    (w : Eu) :
    (unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone σ : Eu →ᵇ Es) w =
      As (σ.val ((unstableGraphBaseHomeomorph hAu hN σ.property hγ1 hεβ).symm w)) +
        (N (σ.val ((unstableGraphBaseHomeomorph hAu hN σ.property hγ1 hεβ).symm w),
          (unstableGraphBaseHomeomorph hAu hN σ.property hγ1 hεβ).symm w)).1 := rfl

private lemma blockPerturbedMap_graph_eq (σ : boundedUnstableGraphSet Es Eu γ) (y : Eu) :
    blockPerturbedMap As Au N (σ.val y, y) =
      ((unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone σ : Eu →ᵇ Es)
        (unstableGraphBaseMap Au N σ.val y), unstableGraphBaseMap Au N σ.val y) :=
  let hinv := symm_unstableGraphBaseHomeomorph_apply_map hAu hN σ.property hγ1 hεβ y
  Prod.ext (by simp only [blockPerturbedMap_apply, unstableHadamardTransform_apply, hinv]) rfl

/-- **Graph image identity**: $F(\Gamma^u(\sigma)) = \Gamma^u(\mathcal{T}_F \sigma)$ for every
$\sigma \in \mathcal{G}_\gamma$. -/
theorem image_unstableLipGraph_eq_unstableHadamardTransform (σ : boundedUnstableGraphSet Es Eu γ) :
    blockPerturbedMap As Au N '' unstableLipGraph ⇑σ.val =
      unstableLipGraph ⇑(unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone σ).val := by
  ext ⟨x, w⟩; constructor
  · rintro ⟨⟨x₀, y⟩, hy, heq⟩; change x₀ = σ.val y at hy; subst hy
    rw [blockPerturbedMap_graph_eq hAs hAu hN hγ1 hεβ hcone σ y] at heq
    cases heq; rfl
  · intro hw; change x = (unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone σ : Eu →ᵇ Es) w at hw
    subst hw; let y : Eu := (unstableGraphBaseHomeomorph hAu hN σ.property hγ1 hεβ).symm w
    have hy_eq := unstableGraphBaseMap_symm_apply hAu hN σ.property hγ1 hεβ w
    exact ⟨(σ.val y, y), rfl, by
      rw [blockPerturbedMap_graph_eq hAs hAu hN hγ1 hεβ hcone σ y,
        hy_eq]⟩

/-- **Forward invariance characterization**: for $\sigma \in \mathcal{G}_\gamma$, one has
$F(\Gamma^u(\sigma)) \subseteq \Gamma^u(\sigma)$ if and only if $\mathcal{T}_F \sigma = \sigma$. -/
theorem image_unstableLipGraph_subset_iff_unstableHadamardTransform_eq
    (σ : boundedUnstableGraphSet Es Eu γ) :
    blockPerturbedMap As Au N '' unstableLipGraph ⇑σ.val ⊆ unstableLipGraph ⇑σ.val ↔
      unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone σ = σ := by
  rw [image_unstableLipGraph_eq_unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone σ]
  exact ⟨fun hsub ↦ Subtype.ext (BoundedContinuousFunction.ext fun w ↦
      mem_unstableLipGraph_iff.mp (hsub (mk_mem_unstableLipGraph_self _ w))),
    fun heq ↦ by rw [heq]⟩

/-- **Supremum-norm Lipschitz bound for the Hadamard graph transform**:
$\|\mathcal{T}_F \sigma_1 - \mathcal{T}_F \sigma_2\|_\infty \le (\alpha + \varepsilon(1 + \gamma))
\|\sigma_1 - \sigma_2\|_\infty$ for all $\sigma_1, \sigma_2 \in \mathcal{G}_\gamma$. -/
theorem norm_unstableHadamardTransform_sub_le (σ₁ σ₂ : boundedUnstableGraphSet Es Eu γ) :
    ‖(unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone σ₁ : Eu →ᵇ Es) -
        (unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone σ₂ : Eu →ᵇ Es)‖ ≤
      (α + (ε : ℝ) * (1 + (γ : ℝ))) * ‖(σ₁ : Eu →ᵇ Es) - (σ₂ : Eu →ᵇ Es)‖ := by
  have hα0 : 0 ≤ α := (norm_nonneg As).trans hAs
  rw [BoundedContinuousFunction.norm_le (by positivity)]; intro w
  rw [sub_apply, unstableHadamardTransform_apply, unstableHadamardTransform_apply]
  let y₁ : Eu := (unstableGraphBaseHomeomorph hAu hN σ₁.property hγ1 hεβ).symm w
  let y₂ : Eu := (unstableGraphBaseHomeomorph hAu hN σ₂.property hγ1 hεβ).symm w
  rcases graph_pair_sub_bounds σ₁.property hγ1 y₁ y₂ with ⟨hσ_diff, hprod_dist⟩
  have hAu_eq : Au (y₁ - y₂) = (N (σ₂.val y₂, y₂)).2 - (N (σ₁.val y₁, y₁)).2 := by
    have hg₁ := unstableGraphBaseMap_symm_apply hAu hN σ₁.property hγ1 hεβ w
    have hg₂ := unstableGraphBaseMap_symm_apply hAu hN σ₂.property hγ1 hεβ w
    rw [unstableGraphBaseMap_apply] at hg₁ hg₂
    calc Au (y₁ - y₂)
        = (Au y₁ + (N (σ₁.val y₁, y₁)).2) - (Au y₂ + (N (σ₂.val y₂, y₂)).2) +
            ((N (σ₂.val y₂, y₂)).2 - (N (σ₁.val y₁, y₁)).2) := by rw [map_sub]; abel
      _ = (N (σ₂.val y₂, y₂)).2 - (N (σ₁.val y₁, y₁)).2 := by rw [hg₁, hg₂, sub_self, zero_add]
  have hy_sub : (β - (ε : ℝ)) * ‖y₁ - y₂‖ ≤ (ε : ℝ) * ‖σ₁.val - σ₂.val‖ := by
    have hN₂ : ‖(N (σ₂.val y₂, y₂)).2 - (N (σ₁.val y₁, y₁)).2‖ ≤
        (ε : ℝ) * (‖y₁ - y₂‖ + ‖σ₁.val - σ₂.val‖) :=
      (norm_snd_le (N (σ₂.val y₂, y₂) - N (σ₁.val y₁, y₁))).trans <|
        (dist_eq_norm (N (σ₂.val y₂, y₂)) _ ▸ hN.dist_le_mul _ _).trans
          (mul_le_mul_of_nonneg_left (dist_comm (σ₁.val y₁, y₁) _ ▸ hprod_dist) ε.coe_nonneg)
    linarith [(mul_norm_le_apply_of_norm_symm_le (ε.coe_nonneg.trans_lt hεβ) hAu (y₁ - y₂)).trans
      (hAu_eq ▸ hN₂)]
  have hcone_y : (α * (γ : ℝ) + (ε : ℝ)) * ‖y₁ - y₂‖ ≤ (γ : ℝ) * ((ε : ℝ) * ‖σ₁.val - σ₂.val‖) :=
    (mul_le_mul_of_nonneg_right hcone (norm_nonneg (y₁ - y₂))).trans <|
      (mul_assoc (γ : ℝ) (β - (ε : ℝ)) ‖y₁ - y₂‖).trans_le
        (mul_le_mul_of_nonneg_left hy_sub γ.coe_nonneg)
  have hfst := norm_clm_add_fst_sub_le hAs hN (σ₁.val y₁) (σ₂.val y₂) (σ₁.val y₁, y₁) (σ₂.val y₂,
    y₂)
  linarith [mul_le_mul_of_nonneg_left hσ_diff hα0,
    mul_le_mul_of_nonneg_left hprod_dist ε.coe_nonneg]
end HadamardOperator

section HadamardContraction
/-- **Strict contraction of the Hadamard graph transform**: when
$\vartheta = \alpha + \varepsilon(1 + \gamma) < 1$, $\mathcal{T}_F : \mathcal{G}_\gamma \to
\mathcal{G}_\gamma$ is a $\vartheta$-contraction. -/
theorem contractingWith_unstableHadamardTransform {Es Eu : Type*} [NormedAddCommGroup Es]
    [NormedSpace ℝ Es] [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [CompleteSpace Eu]
    {As : Es →L[ℝ] Es} {Au : Eu ≃L[ℝ] Eu} {N : (Es × Eu) →ᵇ (Es × Eu)} {α β : ℝ} {ε γ : ℝ≥0}
    (hAs : ‖As‖ ≤ α) (hAu : ‖(Au.symm : Eu →L[ℝ] Eu)‖ ≤ β⁻¹) (hN : LipschitzWith ε ⇑N)
    (hγ1 : (γ : ℝ) ≤ 1) (hεβ : (ε : ℝ) < β)
    (hcone : α * (γ : ℝ) + (ε : ℝ) ≤ (γ : ℝ) * (β - (ε : ℝ)))
    (hθ : α + (ε : ℝ) * (1 + (γ : ℝ)) < 1) :
    ContractingWith (⟨α + (ε : ℝ) * (1 + (γ : ℝ)), by
        have := (norm_nonneg As).trans hAs; positivity⟩ : ℝ≥0)
      (unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone) := by
  refine ⟨NNReal.coe_lt_coe.mp hθ, lipschitzWith_iff_dist_le_mul.mpr fun σ₁ σ₂ ↦ ?_⟩
  change dist (unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone σ₁ : Eu →ᵇ Es)
      (unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone σ₂ : Eu →ᵇ Es) ≤
    (α + (ε : ℝ) * (1 + (γ : ℝ))) * dist (σ₁ : Eu →ᵇ Es) (σ₂ : Eu →ᵇ Es)
  simpa only [dist_eq_norm] using
    norm_unstableHadamardTransform_sub_le hAs hAu hN hγ1 hεβ hcone σ₁ σ₂
end HadamardContraction

section HadamardFixedPoint
variable {Es Eu : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es] [CompleteSpace Es]
  [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [CompleteSpace Eu]
  {As : Es →L[ℝ] Es} {Au : Eu ≃L[ℝ] Eu} {N : (Es × Eu) →ᵇ (Es × Eu)}
  {α β : ℝ} {ε γ : ℝ≥0}
  (hAs : ‖As‖ ≤ α) (hAu : ‖(Au.symm : Eu →L[ℝ] Eu)‖ ≤ β⁻¹) (hN : LipschitzWith ε ⇑N)
  (hγ1 : (γ : ℝ) ≤ 1) (hεβ : (ε : ℝ) < β)
  (hcone : α * (γ : ℝ) + (ε : ℝ) ≤ (γ : ℝ) * (β - (ε : ℝ)))
  (hθ : α + (ε : ℝ) * (1 + (γ : ℝ)) < 1)
include hAs hAu hN hγ1 hεβ hcone hθ
/-- The unique fixed point $\sigma_* \in \mathcal{G}_\gamma \subseteq C_b(E_u, E_s)$ of
`unstableHadamardTransform`. -/
noncomputable def unstableHadamardFixedPt : Eu →ᵇ Es :=
  ((contractingWith_unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone hθ).fixedPoint
    (unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone)).val

lemma unstableHadamardFixedPt_def : unstableHadamardFixedPt hAs hAu hN hγ1 hεβ hcone hθ =
    ((contractingWith_unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone hθ).fixedPoint
      (unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone)).val := rfl

lemma unstableHadamardFixedPt_mem :
    unstableHadamardFixedPt hAs hAu hN hγ1 hεβ hcone hθ ∈ boundedUnstableGraphSet Es Eu γ :=
  ((contractingWith_unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone hθ).fixedPoint
    (unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone)).property

@[simp] lemma unstableHadamardTransform_fixedPt :
    unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone
      ⟨unstableHadamardFixedPt hAs hAu hN hγ1 hεβ hcone hθ,
        unstableHadamardFixedPt_mem hAs hAu hN hγ1 hεβ hcone hθ⟩ =
      ⟨unstableHadamardFixedPt hAs hAu hN hγ1 hεβ hcone hθ,
        unstableHadamardFixedPt_mem hAs hAu hN hγ1 hεβ hcone hθ⟩ :=
  (contractingWith_unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone hθ).fixedPoint_isFixedPt

/-- **Graph-invariance characterization via the Hadamard fixed point**: $\sigma \in
\mathcal{G}_\gamma$ satisfies $F(\Gamma^u(\sigma)) \subseteq \Gamma^u(\sigma)$ iff $\sigma =
\sigma_*$. -/
theorem image_unstableLipGraph_subset_iff_eq_unstableHadamardFixedPt {σ : Eu →ᵇ Es}
    (hσ : σ ∈ boundedUnstableGraphSet Es Eu γ) :
    blockPerturbedMap As Au N '' unstableLipGraph ⇑σ ⊆ unstableLipGraph ⇑σ ↔
      σ = unstableHadamardFixedPt hAs hAu hN hγ1 hεβ hcone hθ := by
  have hcontr := contractingWith_unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone hθ
  rw [image_unstableLipGraph_subset_iff_unstableHadamardTransform_eq hAs hAu hN hγ1 hεβ hcone
    ⟨σ, hσ⟩]
  exact ⟨fun hfp ↦ congr_arg Subtype.val (hcontr.fixedPoint_unique hfp),
    fun heq ↦ by subst heq; exact hcontr.fixedPoint_isFixedPt⟩

/-- **Strict invariance of the Hadamard–Perron unstable graph**:
$F(\Gamma^u(\sigma_*)) = \Gamma^u(\sigma_*)$. -/
theorem image_unstableLipGraph_unstableHadamardFixedPt :
    blockPerturbedMap As Au N ''
        unstableLipGraph ⇑(unstableHadamardFixedPt hAs hAu hN hγ1 hεβ hcone hθ) =
      unstableLipGraph ⇑(unstableHadamardFixedPt hAs hAu hN hγ1 hεβ hcone hθ) := by
  simpa only [unstableHadamardTransform_fixedPt] using
    image_unstableLipGraph_eq_unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone
      ⟨unstableHadamardFixedPt hAs hAu hN hγ1 hεβ hcone hθ,
        unstableHadamardFixedPt_mem hAs hAu hN hγ1 hεβ hcone hθ⟩

/-- **Hadamard–Perron invariant unstable graph theorem**: on real Banach spaces $E_s$ and $E_u$,
there exists a unique $\sigma \in \mathcal{G}_\gamma$ such that
$F(\Gamma^u(\sigma)) = \Gamma^u(\sigma)$. -/
theorem existsUnique_mem_boundedUnstableGraphSet_image_eq :
    ∃! σ : Eu →ᵇ Es, σ ∈ boundedUnstableGraphSet Es Eu γ ∧
      blockPerturbedMap As Au N '' unstableLipGraph ⇑σ = unstableLipGraph ⇑σ :=
  ⟨unstableHadamardFixedPt hAs hAu hN hγ1 hεβ hcone hθ,
    ⟨unstableHadamardFixedPt_mem hAs hAu hN hγ1 hεβ hcone hθ,
      image_unstableLipGraph_unstableHadamardFixedPt hAs hAu hN hγ1 hεβ hcone hθ⟩,
    fun _ ⟨hσ, heq⟩ ↦ (image_unstableLipGraph_subset_iff_eq_unstableHadamardFixedPt
      hAs hAu hN hγ1 hεβ hcone hθ hσ).mp heq.subset⟩

/-- **Origin-fixing of the Hadamard–Perron graph**: if $N(0, 0) = (0, 0)$, then
$\sigma_*(0) = 0$. -/
theorem unstableHadamardFixedPt_zero_of_map_zero (hN0 : N (0, 0) = (0, 0)) :
    unstableHadamardFixedPt hAs hAu hN hγ1 hεβ hcone hθ 0 = 0 := by
  let T := unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone
  have hstep : ∀ σ : boundedUnstableGraphSet Es Eu γ, σ.val 0 = 0 → (T σ).val 0 = 0 :=
    fun σ hσ0 ↦ by
    have hg0 : unstableGraphBaseMap Au N σ.val 0 = 0 := by simp [hσ0, hN0]
    have hsymm0 : (unstableGraphBaseHomeomorph hAu hN σ.property hγ1 hεβ).symm 0 = 0 := by
      simpa only [hg0] using symm_unstableGraphBaseHomeomorph_apply_map hAu hN σ.property hγ1 hεβ 0
    simp [T, hsymm0, hσ0, hN0]
  let z₀ : boundedUnstableGraphSet Es Eu γ := ⟨0, zero_mem_boundedUnstableGraphSet γ⟩
  have hiter : ∀ n : ℕ, (T^[n] z₀).val 0 = 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
  have hlim := (((BoundedContinuousFunction.lipschitz_eval_const (0 : Eu)).continuous.comp
    continuous_subtypeVal).tendsto _).comp
      ((contractingWith_unstableHadamardTransform hAs hAu hN hγ1 hεβ hcone hθ
        ).tendsto_iterate_fixedPoint z₀)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ (hiter n).symm)
end HadamardFixedPoint
end HadamardPerronGraphTransform

/-! ### Non-vacuity and non-tautology witnesses on nontrivial normed spaces -/

section NontrivialWitnesses
/-- Positive nonzero witness for `Dynamics.unstableNormCone` on nontrivial $E_u$
($\gamma \ge 0$). -/
theorem exists_ne_zero_mem_unstableNormCone {Es Eu : Type*} [SeminormedAddCommGroup Es]
    [NormedAddCommGroup Eu] [Nontrivial Eu] {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ v : Es × Eu, v ≠ 0 ∧ v ∈ unstableNormCone Es Eu γ := by
  rcases exists_ne (0 : Eu) with ⟨y₀, hy₀⟩
  exact ⟨(0, y₀), fun h ↦ hy₀ (congr_arg Prod.snd h), by
    simp only [mem_unstableNormCone_iff, norm_zero]; positivity⟩

/-- Non-tautology witness for `Dynamics.unstableNormCone` on any nontrivial normed space $E_s$. -/
theorem exists_notMem_unstableNormCone {Es Eu : Type*} [NormedAddCommGroup Es] [Nontrivial Es]
    [SeminormedAddCommGroup Eu] (γ : ℝ) : ∃ v : Es × Eu, v ∉ unstableNormCone Es Eu γ :=
  let ⟨x₀, hx₀⟩ := exists_ne (0 : Es); ⟨(x₀, 0), by simp [hx₀]⟩

/-- Non-tautology witness for `Dynamics.stableNormCone` on any nontrivial normed space $E_u$. -/
theorem exists_notMem_stableNormCone {Es Eu : Type*} [SeminormedAddCommGroup Es]
    [NormedAddCommGroup Eu] [Nontrivial Eu] (γ : ℝ) :
    ∃ v : Es × Eu, v ∉ stableNormCone Es Eu γ :=
  let ⟨y₀, hy₀⟩ := exists_ne (0 : Eu); ⟨(0, y₀), by simp [hy₀]⟩

/-- Non-tautology witness for `Dynamics.boundedUnstableGraphSet` on nontrivial $E_s, E_u$. -/
theorem exists_notMem_boundedUnstableGraphSet {Es Eu : Type*} [NormedAddCommGroup Es]
    [NormedSpace ℝ Es] [Nontrivial Es] [NormedAddCommGroup Eu] [Nontrivial Eu] (γ : ℝ≥0) :
    ∃ σ : Eu →ᵇ Es, σ ∉ boundedUnstableGraphSet Es Eu γ := by
  rcases exists_ne (0 : Es) with ⟨x₀, hx₀⟩; rcases exists_ne (0 : Eu) with ⟨y₀, hy₀⟩
  have hy_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀; let v : Es := ‖x₀‖⁻¹ • x₀
  have hv : ‖v‖ = 1 := by
    dsimp [v]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
  let c : ℝ := (γ : ℝ) + 1; have hc : 0 < c := by dsimp [c]; positivity
  let σ : Eu →ᵇ Es := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y ↦ (c * min ‖y‖ ‖y₀‖) • v)
    ((continuous_const.mul (continuous_norm.min continuous_const)).smul continuous_const)
    (c * ‖y₀‖) (fun y ↦ by
      rw [norm_smul, hv, mul_one, norm_mul, Real.norm_of_nonneg hc.le,
        Real.norm_of_nonneg (le_min (norm_nonneg y) hy_pos.le)]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le)
  refine ⟨σ, fun hmem ↦ ?_⟩; have hle := hmem.dist_le_mul y₀ 0
  rw [show σ 0 = 0 by simp [σ], show σ y₀ = (c * ‖y₀‖) • v by simp [σ], dist_zero_right,
    dist_zero_right, norm_smul, hv, mul_one, Real.norm_of_nonneg (mul_nonneg hc.le hy_pos.le)]
    at hle
  dsimp [c] at hle; nlinarith

/-- Positive nontrivial witness for `Dynamics.HasUnstableConeExpansion`: on any split product with
nontrivial $E_u$, $(x, y) \mapsto (\frac{1}{2} x, 2 y)$ satisfies `HasUnstableConeExpansion 1 2`
with a nonzero vector in $\mathcal{C}^u_1(E_s, E_u)$. -/
theorem exists_nontrivial_hasUnstableConeExpansion {Es Eu : Type*} [SeminormedAddCommGroup Es]
    [NormedSpace ℝ Es] [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [Nontrivial Eu] :
    ∃ (F : Es × Eu → Es × Eu) (v : Es × Eu),
      v ≠ 0 ∧ v ∈ unstableNormCone Es Eu 1 ∧ HasUnstableConeExpansion 1 2 F := by
  rcases exists_ne_zero_mem_unstableNormCone (Es := Es) (Eu := Eu) zero_le_one with ⟨v, hv0, hv⟩
  refine ⟨fun z ↦ ((1 / 2 : ℝ) • z.1, (2 : ℝ) • z.2), v, hv0, hv, one_pos, one_lt_two,
    fun z₁ z₂ hz ↦ ?_⟩
  rw [mem_unstableNormCone_iff, one_mul, Prod.fst_sub, Prod.snd_sub] at hz
  have hsnd : ‖(2 : ℝ) • z₁.2 - (2 : ℝ) • z₂.2‖ = 2 * ‖z₁.2 - z₂.2‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg zero_le_two]
  have hfst : ‖(1 / 2 : ℝ) • z₁.1 - (1 / 2 : ℝ) • z₂.1‖ = (1 / 2 : ℝ) * ‖z₁.1 - z₂.1‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  refine ⟨?_, hsnd.ge⟩
  rw [mem_unstableNormCone_iff, one_mul, Prod.fst_sub, Prod.snd_sub, hfst, hsnd]
  linarith [norm_nonneg (z₁.2 - z₂.2)]

/-- Non-tautology witness for `Dynamics.HasUnstableConeExpansion`: on any split product with
nontrivial normed $E_u$, the identity map fails unstable cone expansion for all $(\gamma, \mu)$. -/
theorem exists_nontrivial_not_hasUnstableConeExpansion {Es Eu : Type*} [SeminormedAddCommGroup Es]
    [NormedAddCommGroup Eu] [Nontrivial Eu] :
    ∃ F : Es × Eu → Es × Eu, ∀ γ μ : ℝ, ¬ HasUnstableConeExpansion γ μ F :=
  ⟨id, fun γ μ ⟨hγ, hμ, hexp⟩ ↦ by
    rcases exists_ne (0 : Eu) with ⟨y₀, hy₀⟩
    have hmem : ((0 : Es), y₀) - 0 ∈ unstableNormCone Es Eu γ := by
      simp only [sub_zero, mem_unstableNormCone_iff, norm_zero]
      exact mul_nonneg hγ.le (norm_nonneg y₀)
    have hle := (hexp (0, y₀) 0 hmem).2
    simp only [id_eq, Prod.snd_zero, sub_zero] at hle; nlinarith [norm_pos_iff.mpr hy₀]⟩

/-- Active Banach-space witness for `Dynamics.unstableHadamardFixedPt`: on any real Banach spaces
$E_s, E_u$, $(x, y) \mapsto (0, y)$ satisfies all Hadamard–Perron hypotheses ($\alpha = 0$,
$\beta = 1$, $\varepsilon = 0$, $\gamma = 1$) with unique invariant graph $\sigma_* = 0$. -/
theorem unstableHadamardFixedPt_zero_clm_eq_zero {Es Eu : Type*} [NormedAddCommGroup Es]
    [NormedSpace ℝ Es] [CompleteSpace Es] [NormedAddCommGroup Eu] [NormedSpace ℝ Eu]
    [CompleteSpace Eu] :
    ∃ hAu : ‖((ContinuousLinearEquiv.refl ℝ Eu).symm : Eu →L[ℝ] Eu)‖ ≤ (1 : ℝ)⁻¹,
      unstableHadamardFixedPt (As := (0 : Es →L[ℝ] Es)) (N := (0 : (Es × Eu) →ᵇ (Es × Eu)))
        (α := 0) (ε := 0) (γ := 1) (by simp) hAu (by simp) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) = 0 := by
  refine ⟨by simpa using ContinuousLinearMap.norm_id_le,
    ((image_unstableLipGraph_subset_iff_eq_unstableHadamardFixedPt (As := (0 : Es →L[ℝ] Es))
      (N := (0 : (Es × Eu) →ᵇ (Es × Eu))) (α := 0) (ε := 0) (γ := 1) (by simp) _ (by simp)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (zero_mem_boundedUnstableGraphSet 1)).mp ?_).symm⟩
  rintro _ ⟨⟨x, y⟩, hx, rfl⟩; change x = (0 : Eu →ᵇ Es) y at hx; rw [zero_apply] at hx; subst hx
  simp
end NontrivialWitnesses

end Dynamics
