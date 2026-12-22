module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.Complement
public import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Pełczyński Decomposition Method and $\ell_\infty$ Block Isometries

This module develops complemented-subspace continuous linear embeddings on topological modules
together with reindexing, coproduct-splitting, dependent-sum flattening, head-and-tail shifting,
and coordinatewise mapping operators on `lp` spaces at exponent $\infty$, culminating in
Pełczyński's decomposition theorem.

## Main declarations

- `ContinuousLinearMap.IsComplementedSubspaceIso`: continuous linear retraction-section embeddings
  between topological modules, with reflexivity, transitivity, equivalence invariance, and
  splitting `ContinuousLinearMap.IsComplementedSubspaceIso.exists_continuousLinearEquiv_prod`
  via `Submodule.prodEquivOfIsTopCompl`.
- `lp.inftyCongr`, `lp.inftySumEquivProd`, `lp.inftySigmaEquiv`, `lp.inftyProdEquiv`: reindexing,
  coproduct-splitting, and dependent/Cartesian flattening linear isometries on $\ell_\infty$.
- `lp.pelczynskiHeadSplitEquiv`, `lp.inftyMapCLM`, `lp.inftyMapContinuousLinearEquiv`,
  `lp.inftyProdCodomainEquiv`: shift, coordinatewise map/equivalence, and codomain-product
  isometry on $\ell_\infty$.
- `lp.pelczynskiAbsorbRightEquiv`, `lp.pelczynskiAbsorbLeftEquiv`, `lp.pelczynskiDirectSumEquiv`,
  `lp.nonempty_continuousLinearEquiv_of_pelczynski`: Pełczyński's right/left absorption and
  decomposition theorem yielding $X \simeq_L[\mathbb{K}] Y$ when $X$ and $Y$ embed as complemented
  subspaces of each other and $Y \simeq_L[\mathbb{K}] \ell_\infty(\mathbb{N}, Y)$.
-/

@[expose] public section

namespace ContinuousLinearMap

/-- A topological `𝕜`-module `X` embeds isomorphically as a complemented submodule of `Y` if there
exist continuous `𝕜`-linear maps `J : X →L[𝕜] Y` and `R : Y →L[𝕜] X` satisfying
`R.comp J = ContinuousLinearMap.id 𝕜 X`. -/
def IsComplementedSubspaceIso (𝕜 X Y : Type*) [Ring 𝕜] [TopologicalSpace X] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace Y] [AddCommGroup Y] [Module 𝕜 Y] : Prop :=
  ∃ (J : X →L[𝕜] Y) (R : Y →L[𝕜] X), R.comp J = ContinuousLinearMap.id 𝕜 X

theorem isComplementedSubspaceIso_def (𝕜 X Y : Type*) [Ring 𝕜] [TopologicalSpace X]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace Y] [AddCommGroup Y] [Module 𝕜 Y] :
    IsComplementedSubspaceIso 𝕜 X Y =
      ∃ (J : X →L[𝕜] Y) (R : Y →L[𝕜] X), R.comp J = ContinuousLinearMap.id 𝕜 X := rfl

/-- Every topological module embeds as a complemented submodule of itself via the identity map. -/
theorem IsComplementedSubspaceIso.refl (𝕜 X : Type*) [Ring 𝕜]
    [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X] : IsComplementedSubspaceIso 𝕜 X X :=
  ⟨ContinuousLinearMap.id 𝕜 X, ContinuousLinearMap.id 𝕜 X, ContinuousLinearMap.id_comp _⟩

section Basic

variable {𝕜 X Y Z : Type*} [Ring 𝕜] [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X]
  [TopologicalSpace Y] [AddCommGroup Y] [Module 𝕜 Y]
  [TopologicalSpace Z] [AddCommGroup Z] [Module 𝕜 Z]

@[simp, grind =] theorem isComplementedSubspaceIso_iff : IsComplementedSubspaceIso 𝕜 X Y ↔
    ∃ (J : X →L[𝕜] Y) (R : Y →L[𝕜] X), R.comp J = ContinuousLinearMap.id 𝕜 X := Iff.rfl

/-- Complemented-subspace continuous linear embeddings compose transitively. -/
theorem IsComplementedSubspaceIso.trans
    (hXY : IsComplementedSubspaceIso 𝕜 X Y) (hYZ : IsComplementedSubspaceIso 𝕜 Y Z) :
    IsComplementedSubspaceIso 𝕜 X Z := by
  rcases hXY with ⟨J₁, R₁, h₁⟩; rcases hYZ with ⟨J₂, R₂, h₂⟩
  refine ⟨J₂.comp J₁, R₁.comp R₂, ?_⟩
  rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc R₂ J₂ J₁, h₂,
    ContinuousLinearMap.id_comp, h₁]

/-- Every continuous linear equivalence `X ≃L[𝕜] Y` makes `X` a complemented submodule of `Y`. -/
theorem IsComplementedSubspaceIso.of_continuousLinearEquiv (e : X ≃L[𝕜] Y) :
    IsComplementedSubspaceIso 𝕜 X Y :=
  ⟨e.toContinuousLinearMap, e.symm.toContinuousLinearMap, by ext x; simp⟩

/-- Complemented-subspace continuous linear embeddability is invariant under continuous linear
equivalences on both arguments. -/
theorem IsComplementedSubspaceIso.congr {X' Y' : Type*}
    [TopologicalSpace X'] [AddCommGroup X'] [Module 𝕜 X']
    [TopologicalSpace Y'] [AddCommGroup Y'] [Module 𝕜 Y'] (eX : X ≃L[𝕜] X') (eY : Y ≃L[𝕜] Y') :
    IsComplementedSubspaceIso 𝕜 X Y ↔ IsComplementedSubspaceIso 𝕜 X' Y' :=
  ⟨fun h ↦ (IsComplementedSubspaceIso.of_continuousLinearEquiv eX.symm).trans
      (h.trans (IsComplementedSubspaceIso.of_continuousLinearEquiv eY)),
   fun h ↦ (IsComplementedSubspaceIso.of_continuousLinearEquiv eX).trans
      (h.trans (IsComplementedSubspaceIso.of_continuousLinearEquiv eY.symm))⟩

/-- Every complemented-subspace embedding admits an injective continuous linear map `X →L[𝕜] Y`. -/
theorem IsComplementedSubspaceIso.exists_injective (h : IsComplementedSubspaceIso 𝕜 X Y) :
    ∃ J : X →L[𝕜] Y, Function.Injective J :=
  let ⟨J, _, hRJ⟩ := h; ⟨J, Function.LeftInverse.injective fun x ↦ DFunLike.congr_fun hRJ x⟩

end Basic

section Splitting

variable {𝕜 X Y : Type*} [Ring 𝕜] [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X]
  [TopologicalSpace Y] [AddCommGroup Y] [IsTopologicalAddGroup Y] [Module 𝕜 Y]

/-- Direct-product splitting `Y ≃L[𝕜] X × (J.comp R).ker` induced via
`Submodule.prodEquivOfIsTopCompl` by continuous linear maps `J : X →L[𝕜] Y` and `R : Y →L[𝕜] X`
with `R.comp J = ContinuousLinearMap.id 𝕜 X` on a topological additive group `Y`. -/
noncomputable def equivProdKerOfCompEqId {J : X →L[𝕜] Y} {R : Y →L[𝕜] X}
    (hRJ : R.comp J = ContinuousLinearMap.id 𝕜 X) :
    Y ≃L[𝕜] X × (J.toLinearMap.comp R.toLinearMap).ker :=
  let hLeft : Function.LeftInverse R J := fun x ↦ DFunLike.congr_fun hRJ x
  let hTop : J.range.IsTopCompl (J.toLinearMap.comp R.toLinearMap).ker :=
    (LinearMap.ker_comp_of_ker_eq_bot R.toLinearMap
      (LinearMap.ker_eq_bot_of_injective hLeft.injective)).symm ▸
      J.isTopCompl_range_ker_of_leftInverse R hLeft
  let eRange : X ≃L[𝕜] J.range := ContinuousLinearEquiv.ofContinuousLinearMap
    (J.codRestrict J.range (LinearMap.mem_range_self J.toLinearMap))
    (R.comp J.range.subtypeL)
    (ContinuousLinearMap.ext fun y ↦ Subtype.ext <| by
      obtain ⟨x, hx⟩ := y.property
      change J (R y.val) = y.val; rw [← hx]; exact congrArg J (hLeft x))
    (ContinuousLinearMap.ext hLeft)
  (Submodule.prodEquivOfIsTopCompl J.range _ hTop).symm.trans
    (eRange.symm.prodCongr (ContinuousLinearEquiv.refl 𝕜 _))

theorem equivProdKerOfCompEqId_def {J : X →L[𝕜] Y} {R : Y →L[𝕜] X}
    (hRJ : R.comp J = ContinuousLinearMap.id 𝕜 X) :
    equivProdKerOfCompEqId hRJ =
      let hLeft : Function.LeftInverse R J := fun x ↦ DFunLike.congr_fun hRJ x
      let hTop : J.range.IsTopCompl (J.toLinearMap.comp R.toLinearMap).ker :=
        (LinearMap.ker_comp_of_ker_eq_bot R.toLinearMap
          (LinearMap.ker_eq_bot_of_injective hLeft.injective)).symm ▸
          J.isTopCompl_range_ker_of_leftInverse R hLeft
      let eRange : X ≃L[𝕜] J.range := ContinuousLinearEquiv.ofContinuousLinearMap
        (J.codRestrict J.range (LinearMap.mem_range_self J.toLinearMap))
        (R.comp J.range.subtypeL)
        (ContinuousLinearMap.ext fun y ↦ Subtype.ext <| by
          obtain ⟨x, hx⟩ := y.property
          change J (R y.val) = y.val; rw [← hx]; exact congrArg J (hLeft x))
        (ContinuousLinearMap.ext hLeft)
      (Submodule.prodEquivOfIsTopCompl J.range _ hTop).symm.trans
        (eRange.symm.prodCongr (ContinuousLinearEquiv.refl 𝕜 _)) := rfl

@[simp, grind =] theorem equivProdKerOfCompEqId_symm_apply {J : X →L[𝕜] Y} {R : Y →L[𝕜] X}
    (hRJ : R.comp J = ContinuousLinearMap.id 𝕜 X)
    (p : X × (J.toLinearMap.comp R.toLinearMap).ker) :
    (equivProdKerOfCompEqId hRJ).symm p = J p.1 + p.2 := by
  simp only [equivProdKerOfCompEqId_def, ContinuousLinearEquiv.symm_trans_apply,
    ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.symm_symm,
    ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.refl_apply]; rfl

@[simp, grind =] theorem equivProdKerOfCompEqId_fst {J : X →L[𝕜] Y} {R : Y →L[𝕜] X}
    (hRJ : R.comp J = ContinuousLinearMap.id 𝕜 X) (y : Y) :
    (equivProdKerOfCompEqId hRJ y).1 = R y := by
  let p := equivProdKerOfCompEqId hRJ y
  have hy : y = J p.1 + (p.2 : Y) := by
    have hsymm := (equivProdKerOfCompEqId hRJ).symm_apply_apply y
    rwa [equivProdKerOfCompEqId_symm_apply, eq_comm] at hsymm
  have hRp2 : R (p.2 : Y) = 0 := by
    have hJR : J (R (p.2 : Y)) = 0 := p.2.property
    have h0 : R (J (R (p.2 : Y))) = R 0 := congrArg R hJR
    have h1 : R (J (R (p.2 : Y))) = R (p.2 : Y) := DFunLike.congr_fun hRJ (R (p.2 : Y))
    rwa [h1, map_zero] at h0
  have hRJp : R (J p.1) = p.1 := DFunLike.congr_fun hRJ p.1
  calc p.1 = R (J p.1) + R (p.2 : Y) := by rw [hRJp, hRp2, add_zero]
    _ = R y := by rw [← map_add, ← hy]

@[simp, grind =] theorem equivProdKerOfCompEqId_snd_coe {J : X →L[𝕜] Y} {R : Y →L[𝕜] X}
    (hRJ : R.comp J = ContinuousLinearMap.id 𝕜 X) (y : Y) :
    ((equivProdKerOfCompEqId hRJ y).2 : Y) = y - J (R y) := by
  have hsymm := (equivProdKerOfCompEqId hRJ).symm_apply_apply y
  rw [equivProdKerOfCompEqId_symm_apply, equivProdKerOfCompEqId_fst] at hsymm
  exact eq_sub_of_add_eq' hsymm

/-- If `X` embeds isomorphically as a complemented submodule of a topological additive group `Y`,
then `Y` splits topologically and linearly as `Y ≃L[𝕜] X × (J.comp R).ker` for a continuous linear
retraction-section pair `(J, R)`. -/
theorem IsComplementedSubspaceIso.exists_continuousLinearEquiv_prod
    (h : IsComplementedSubspaceIso 𝕜 X Y) :
    ∃ (J : X →L[𝕜] Y) (R : Y →L[𝕜] X),
      R.comp J = ContinuousLinearMap.id 𝕜 X ∧ Nonempty (Y ≃L[𝕜] X × (J.comp R).ker) :=
  let ⟨J, R, hRJ⟩ := h; ⟨J, R, hRJ, ⟨equivProdKerOfCompEqId hRJ⟩⟩

end Splitting

/-- Positive witness on nontrivial carriers: `ℝ` embeds as a complemented subspace of `ℝ × ℝ`. -/
theorem isComplementedSubspaceIso_real_prod : IsComplementedSubspaceIso ℝ ℝ (ℝ × ℝ) :=
  ⟨ContinuousLinearMap.inl ℝ ℝ ℝ, ContinuousLinearMap.fst ℝ ℝ ℝ, by ext; simp⟩

/-- Negative witness on nontrivial carriers: `ℝ × ℝ` is not a complemented subspace of `ℝ`. -/
theorem not_isComplementedSubspaceIso_prod_real : ¬ IsComplementedSubspaceIso ℝ (ℝ × ℝ) ℝ := by
  intro h; obtain ⟨J, hJ⟩ := h.exists_injective
  let a : ℝ := J (1, 0); let b : ℝ := J (0, 1)
  by_cases ha : a = 0
  · exact one_ne_zero (Prod.mk.inj (hJ (ha.trans (map_zero J).symm))).1
  · have hlin : b • ((1 : ℝ), (0 : ℝ)) + (-a) • ((0 : ℝ), (1 : ℝ)) = (b, -a) := by ext <;> simp
    have hmap : J (b, -a) = 0 := by
      rw [← hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      change b * a + -a * b = 0; ring
    exact ha (neg_eq_zero.mp (Prod.mk.inj (hJ (hmap.trans (map_zero J).symm))).2)

end ContinuousLinearMap

namespace lp

open scoped ENNReal

/-- Pointwise norm upper bound criterion for membership in `lp` at exponent $\infty$. -/
theorem memℓp_infty_of_forall_le {α : Type*} {G : α → Type*} [∀ i, NormedAddCommGroup (G i)]
    {f : ∀ i, G i} (C : ℝ) (hf : ∀ i, ‖f i‖ ≤ C) : Memℓp f ⊤ :=
  memℓp_infty ⟨C, by rintro _ ⟨i, rfl⟩; exact hf i⟩

section BlockIsometries

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Reindexing linear isometric equivalence on `lp` at exponent $\infty$ over a normed field
$\mathbb{K}$ induced by a bijection $e : \alpha \simeq \beta$ of index types, sending $f$ to
$b \mapsto f(e^{-1}(b))$. -/
noncomputable def inftyCongr {α β : Type*} (e : α ≃ β) :
    lp (fun _ : α ↦ E) ⊤ ≃ₗᵢ[𝕜] lp (fun _ : β ↦ E) ⊤ where
  toFun f := ⟨fun b ↦ f (e.symm b), memℓp_infty_of_forall_le ‖f‖ fun b ↦
    lp.norm_apply_le_norm ENNReal.top_ne_zero f (e.symm b)⟩
  invFun g := ⟨fun a ↦ g (e a), memℓp_infty_of_forall_le ‖g‖ fun a ↦
    lp.norm_apply_le_norm ENNReal.top_ne_zero g (e a)⟩
  left_inv f := by ext a; simp
  right_inv g := by ext b; simp
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' f := by
    let g : lp (fun _ : β ↦ E) ⊤ := ⟨fun b ↦ f (e.symm b), memℓp_infty_of_forall_le ‖f‖ fun b ↦
      lp.norm_apply_le_norm ENNReal.top_ne_zero f (e.symm b)⟩
    exact le_antisymm
      (lp.norm_le_of_forall_le (norm_nonneg f) fun b ↦ lp.norm_apply_le_norm (by simp) f (e.symm b))
      (lp.norm_le_of_forall_le (norm_nonneg g) fun a ↦
        by simpa [g] using lp.norm_apply_le_norm (by simp) g (e a))

theorem inftyCongr_def {α β : Type*} (e : α ≃ β) (f : lp (fun _ : α ↦ E) ⊤) :
    (inftyCongr (𝕜 := 𝕜) e f : β → E) = fun b ↦ f (e.symm b) := rfl

@[simp, grind =] theorem inftyCongr_apply {α β : Type*} (e : α ≃ β) (f : lp (fun _ : α ↦ E) ⊤)
    (b : β) : inftyCongr (𝕜 := 𝕜) e f b = f (e.symm b) := rfl

@[simp, grind =] theorem inftyCongr_symm_apply {α β : Type*} (e : α ≃ β)
    (g : lp (fun _ : β ↦ E) ⊤) (a : α) : (inftyCongr (𝕜 := 𝕜) e).symm g a = g (e a) := rfl

@[simp, grind =] theorem inftyCongr_refl (α : Type*) :
    inftyCongr (𝕜 := 𝕜) (E := E) (Equiv.refl α) = LinearIsometryEquiv.refl 𝕜 _ := by ext _ _; rfl

/-- Functoriality of `lp.inftyCongr` with respect to equivalence composition `e₁.trans e₂`. -/
theorem inftyCongr_trans {α β γ : Type*} (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    inftyCongr (𝕜 := 𝕜) (E := E) (e₁.trans e₂) =
      (inftyCongr (𝕜 := 𝕜) e₁).trans (inftyCongr (𝕜 := 𝕜) e₂) := by ext _ _; rfl

@[simp, grind =] theorem inftyCongr_symm {α β : Type*} (e : α ≃ β) :
    (inftyCongr (𝕜 := 𝕜) (E := E) e).symm = inftyCongr (𝕜 := 𝕜) e.symm := by ext _ _; rfl

/-- Canonical linear isometric equivalence over a normed field $\mathbb{K}$ between
$\ell_\infty(\alpha \oplus \beta, E)$ and the product
$\ell_\infty(\alpha, E) \times \ell_\infty(\beta, E)$ under the maximum product norm. -/
noncomputable def inftySumEquivProd (α β : Type*) :
    lp (fun _ : α ⊕ β ↦ E) ⊤ ≃ₗᵢ[𝕜] lp (fun _ : α ↦ E) ⊤ × lp (fun _ : β ↦ E) ⊤ where
  toFun f :=
    (⟨fun a ↦ f (.inl a), memℓp_infty_of_forall_le ‖f‖ fun a ↦
        lp.norm_apply_le_norm ENNReal.top_ne_zero f (.inl a)⟩,
     ⟨fun b ↦ f (.inr b), memℓp_infty_of_forall_le ‖f‖ fun b ↦
        lp.norm_apply_le_norm ENNReal.top_ne_zero f (.inr b)⟩)
  invFun p := ⟨Sum.elim p.1 p.2, memℓp_infty_of_forall_le ‖p‖ fun x ↦ by
    cases x with
    | inl a => exact (lp.norm_apply_le_norm ENNReal.top_ne_zero p.1 a).trans (le_max_left _ _)
    | inr b => exact (lp.norm_apply_le_norm ENNReal.top_ne_zero p.2 b).trans (le_max_right _ _)⟩
  left_inv f := by ext x; cases x <;> rfl
  right_inv _ := by ext <;> rfl
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  norm_map' f := by
    let f₁ : lp (fun _ : α ↦ E) ⊤ := ⟨fun a ↦ f (.inl a), memℓp_infty_of_forall_le ‖f‖ fun a ↦
      lp.norm_apply_le_norm ENNReal.top_ne_zero f (.inl a)⟩
    let f₂ : lp (fun _ : β ↦ E) ⊤ := ⟨fun b ↦ f (.inr b), memℓp_infty_of_forall_le ‖f‖ fun b ↦
      lp.norm_apply_le_norm ENNReal.top_ne_zero f (.inr b)⟩; rw [Prod.norm_mk]
    refine le_antisymm (max_le
      (lp.norm_le_of_forall_le (norm_nonneg f) fun a ↦
        lp.norm_apply_le_norm ENNReal.top_ne_zero f (.inl a))
      (lp.norm_le_of_forall_le (norm_nonneg f) fun b ↦
        lp.norm_apply_le_norm ENNReal.top_ne_zero f (.inr b)))
      (lp.norm_le_of_forall_le ((norm_nonneg f₁).trans (le_max_left _ _)) fun x ↦ ?_)
    cases x with
    | inl a => exact (lp.norm_apply_le_norm ENNReal.top_ne_zero f₁ a).trans (le_max_left _ _)
    | inr b => exact (lp.norm_apply_le_norm ENNReal.top_ne_zero f₂ b).trans (le_max_right _ _)

theorem inftySumEquivProd_def (α β : Type*) (f : lp (fun _ : α ⊕ β ↦ E) ⊤) :
    ((inftySumEquivProd (𝕜 := 𝕜) α β f).1 : α → E) = (fun a ↦ f (.inl a)) ∧
      ((inftySumEquivProd (𝕜 := 𝕜) α β f).2 : β → E) = (fun b ↦ f (.inr b)) := ⟨rfl, rfl⟩

@[simp, grind =] theorem inftySumEquivProd_fst_apply {α β : Type*}
    (f : lp (fun _ : α ⊕ β ↦ E) ⊤) (a : α) :
    (inftySumEquivProd (𝕜 := 𝕜) α β f).1 a = f (Sum.inl a) := rfl

@[simp, grind =] theorem inftySumEquivProd_snd_apply {α β : Type*}
    (f : lp (fun _ : α ⊕ β ↦ E) ⊤) (b : β) :
    (inftySumEquivProd (𝕜 := 𝕜) α β f).2 b = f (Sum.inr b) := rfl

@[simp, grind =] theorem inftySumEquivProd_symm_inl {α β : Type*}
    (p : lp (fun _ : α ↦ E) ⊤ × lp (fun _ : β ↦ E) ⊤) (a : α) :
    (inftySumEquivProd (𝕜 := 𝕜) α β).symm p (Sum.inl a) = p.1 a := rfl

@[simp, grind =] theorem inftySumEquivProd_symm_inr {α β : Type*}
    (p : lp (fun _ : α ↦ E) ⊤ × lp (fun _ : β ↦ E) ⊤) (b : β) :
    (inftySumEquivProd (𝕜 := 𝕜) α β).symm p (Sum.inr b) = p.2 b := rfl

/-- Canonical linear isometric equivalence over a normed field $\mathbb{K}$ flattening an
$\ell_\infty$-sum of $\ell_\infty$-spaces over $\Sigma i : \alpha, \beta(i)$. -/
noncomputable def inftySigmaEquiv {α : Type*} (β : α → Type*) :
    lp (fun i : α ↦ lp (fun _ : β i ↦ E) ⊤) ⊤ ≃ₗᵢ[𝕜] lp (fun _ : Σ i, β i ↦ E) ⊤ where
  toFun F := ⟨fun p ↦ F p.1 p.2, memℓp_infty_of_forall_le ‖F‖ fun p ↦
    (lp.norm_apply_le_norm ENNReal.top_ne_zero (F p.1) p.2).trans
      (lp.norm_apply_le_norm ENNReal.top_ne_zero F p.1)⟩
  invFun g := ⟨fun i ↦ ⟨fun j ↦ g ⟨i, j⟩, memℓp_infty_of_forall_le ‖g‖ fun j ↦
      lp.norm_apply_le_norm ENNReal.top_ne_zero g ⟨i, j⟩⟩,
    memℓp_infty_of_forall_le ‖g‖ fun i ↦ lp.norm_le_of_forall_le (norm_nonneg g) fun j ↦
      lp.norm_apply_le_norm ENNReal.top_ne_zero g ⟨i, j⟩⟩
  left_inv _ := by ext _ _; rfl
  right_inv _ := by ext ⟨_, _⟩; rfl
  map_add' _ _ := by ext ⟨_, _⟩; rfl
  map_smul' _ _ := by ext ⟨_, _⟩; rfl
  norm_map' F := by
    let g : lp (fun _ : Σ i, β i ↦ E) ⊤ := ⟨fun p ↦ F p.1 p.2, memℓp_infty_of_forall_le ‖F‖ fun p ↦
      (lp.norm_apply_le_norm ENNReal.top_ne_zero (F p.1) p.2).trans
        (lp.norm_apply_le_norm ENNReal.top_ne_zero F p.1)⟩
    exact le_antisymm (lp.norm_le_of_forall_le (norm_nonneg F) fun p ↦
        (lp.norm_apply_le_norm ENNReal.top_ne_zero (F p.1) p.2).trans
          (lp.norm_apply_le_norm ENNReal.top_ne_zero F p.1))
      (lp.norm_le_of_forall_le (norm_nonneg g) fun i ↦
        lp.norm_le_of_forall_le (norm_nonneg g) fun j ↦
          lp.norm_apply_le_norm ENNReal.top_ne_zero g ⟨i, j⟩)

theorem inftySigmaEquiv_def {α : Type*} (β : α → Type*)
    (F : lp (fun i : α ↦ lp (fun _ : β i ↦ E) ⊤) ⊤) :
    (inftySigmaEquiv (𝕜 := 𝕜) β F : (Σ i, β i) → E) = fun p ↦ F p.1 p.2 := rfl

@[simp, grind =] theorem inftySigmaEquiv_apply {α : Type*} {β : α → Type*}
    (F : lp (fun i : α ↦ lp (fun _ : β i ↦ E) ⊤) ⊤) (p : Σ i, β i) :
    inftySigmaEquiv (𝕜 := 𝕜) β F p = F p.1 p.2 := rfl

@[simp, grind =] theorem inftySigmaEquiv_symm_apply {α : Type*} {β : α → Type*}
    (g : lp (fun _ : Σ i, β i ↦ E) ⊤) (i : α) (j : β i) :
    (inftySigmaEquiv (𝕜 := 𝕜) β).symm g i j = g ⟨i, j⟩ := rfl

/-- Canonical linear isometric equivalence over a normed field $\mathbb{K}$ between
$\ell_\infty(\alpha, \ell_\infty(\beta, E))$ and $\ell_\infty(\alpha \times \beta, E)$. -/
noncomputable def inftyProdEquiv (α β : Type*) :
    lp (fun _ : α ↦ lp (fun _ : β ↦ E) ⊤) ⊤ ≃ₗᵢ[𝕜] lp (fun _ : α × β ↦ E) ⊤ :=
  (inftySigmaEquiv (𝕜 := 𝕜) (fun _ : α ↦ β)).trans
    (inftyCongr (𝕜 := 𝕜) (Equiv.sigmaEquivProd α β))

theorem inftyProdEquiv_def (α β : Type*) (F : lp (fun _ : α ↦ lp (fun _ : β ↦ E) ⊤) ⊤) :
    inftyProdEquiv (𝕜 := 𝕜) α β F =
      inftyCongr (𝕜 := 𝕜) (Equiv.sigmaEquivProd α β)
        (inftySigmaEquiv (𝕜 := 𝕜) (fun _ : α ↦ β) F) := rfl

@[simp, grind =] theorem inftyProdEquiv_apply {α β : Type*}
    (F : lp (fun _ : α ↦ lp (fun _ : β ↦ E) ⊤) ⊤) (p : α × β) :
    inftyProdEquiv (𝕜 := 𝕜) α β F p = F p.1 p.2 := rfl

@[simp, grind =] theorem inftyProdEquiv_symm_apply {α β : Type*}
    (g : lp (fun _ : α × β ↦ E) ⊤) (a : α) (b : β) :
    (inftyProdEquiv (𝕜 := 𝕜) α β).symm g a b = g (a, b) := rfl

/-- Head-and-tail linear isometric equivalence over a normed field $\mathbb{K}$ splitting
$\ell_\infty(\mathbb{N}, Z)$ into its zero-coordinate $Z$ and shifted tail
$\ell_\infty(\mathbb{N}, Z)$. -/
noncomputable def pelczynskiHeadSplitEquiv (Z : Type*) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] :
    lp (fun _ : ℕ ↦ Z) ⊤ ≃ₗᵢ[𝕜] Z × lp (fun _ : ℕ ↦ Z) ⊤ where
  toFun f := (f 0, ⟨fun n ↦ f (n + 1), memℓp_infty_of_forall_le ‖f‖ fun n ↦
    lp.norm_apply_le_norm ENNReal.top_ne_zero f (n + 1)⟩)
  invFun p := ⟨fun n ↦ Nat.casesOn n p.1 (fun k ↦ p.2 k), memℓp_infty_of_forall_le ‖p‖ fun n ↦ by
    cases n with
    | zero => exact le_max_left ‖p.1‖ ‖p.2‖
    | succ k => exact (lp.norm_apply_le_norm ENNReal.top_ne_zero p.2 k).trans (le_max_right _ _)⟩
  left_inv f := by ext n; cases n <;> rfl
  right_inv _ := by ext <;> rfl
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  norm_map' f := by
    let t : lp (fun _ : ℕ ↦ Z) ⊤ := ⟨fun n ↦ f (n + 1), memℓp_infty_of_forall_le ‖f‖ fun n ↦
      lp.norm_apply_le_norm ENNReal.top_ne_zero f (n + 1)⟩; rw [Prod.norm_mk]
    refine le_antisymm (max_le (lp.norm_apply_le_norm ENNReal.top_ne_zero f 0)
        (lp.norm_le_of_forall_le (norm_nonneg f) fun n ↦
          lp.norm_apply_le_norm ENNReal.top_ne_zero f (n + 1)))
      (lp.norm_le_of_forall_le ((norm_nonneg (f 0)).trans (le_max_left _ _)) fun n ↦ ?_)
    cases n with
    | zero => exact le_max_left ‖f 0‖ ‖t‖
    | succ k => exact (lp.norm_apply_le_norm ENNReal.top_ne_zero t k).trans (le_max_right _ _)

theorem pelczynskiHeadSplitEquiv_def (Z : Type*) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (f : lp (fun _ : ℕ ↦ Z) ⊤) :
    (pelczynskiHeadSplitEquiv (𝕜 := 𝕜) Z f).1 = f 0 ∧
      ((pelczynskiHeadSplitEquiv (𝕜 := 𝕜) Z f).2 : ℕ → Z) = fun n ↦ f (n + 1) := ⟨rfl, rfl⟩

@[simp, grind =] theorem pelczynskiHeadSplitEquiv_fst {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] (f : lp (fun _ : ℕ ↦ Z) ⊤) :
    (pelczynskiHeadSplitEquiv (𝕜 := 𝕜) Z f).1 = f 0 := rfl

@[simp, grind =] theorem pelczynskiHeadSplitEquiv_snd_apply {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] (f : lp (fun _ : ℕ ↦ Z) ⊤) (n : ℕ) :
    (pelczynskiHeadSplitEquiv (𝕜 := 𝕜) Z f).2 n = f (n + 1) := rfl

@[simp, grind =] theorem pelczynskiHeadSplitEquiv_symm_zero {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] (p : Z × lp (fun _ : ℕ ↦ Z) ⊤) :
    (pelczynskiHeadSplitEquiv (𝕜 := 𝕜) Z).symm p 0 = p.1 := rfl

@[simp, grind =] theorem pelczynskiHeadSplitEquiv_symm_succ {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] (p : Z × lp (fun _ : ℕ ↦ Z) ⊤) (n : ℕ) :
    (pelczynskiHeadSplitEquiv (𝕜 := 𝕜) Z).symm p (n + 1) = p.2 n := rfl

end BlockIsometries

section ProdCodomain

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Canonical linear isometric equivalence over a normed field $\mathbb{K}$ between
$\ell_\infty(\alpha, E \times F)$ and $\ell_\infty(\alpha, E) \times \ell_\infty(\alpha, F)$. -/
noncomputable def inftyProdCodomainEquiv (α E F : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] :
    lp (fun _ : α ↦ E × F) ⊤ ≃ₗᵢ[𝕜] lp (fun _ : α ↦ E) ⊤ × lp (fun _ : α ↦ F) ⊤ where
  toFun f :=
    (⟨fun a ↦ (f a).1, memℓp_infty_of_forall_le ‖f‖ fun a ↦
        (le_max_left ‖(f a).1‖ ‖(f a).2‖).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero f a)⟩,
     ⟨fun a ↦ (f a).2, memℓp_infty_of_forall_le ‖f‖ fun a ↦
        (le_max_right ‖(f a).1‖ ‖(f a).2‖).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero f a)⟩)
  invFun p := ⟨fun a ↦ (p.1 a, p.2 a), memℓp_infty_of_forall_le ‖p‖ fun a ↦ max_le
    ((lp.norm_apply_le_norm ENNReal.top_ne_zero p.1 a).trans (le_max_left ‖p.1‖ ‖p.2‖))
    ((lp.norm_apply_le_norm ENNReal.top_ne_zero p.2 a).trans (le_max_right ‖p.1‖ ‖p.2‖))⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  norm_map' f := by
    let f₁ : lp (fun _ : α ↦ E) ⊤ := ⟨fun a ↦ (f a).1, memℓp_infty_of_forall_le ‖f‖ fun a ↦
      (le_max_left ‖(f a).1‖ ‖(f a).2‖).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero f a)⟩
    let f₂ : lp (fun _ : α ↦ F) ⊤ := ⟨fun a ↦ (f a).2, memℓp_infty_of_forall_le ‖f‖ fun a ↦
      (le_max_right ‖(f a).1‖ ‖(f a).2‖).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero f a)⟩
    rw [Prod.norm_mk]
    exact le_antisymm (max_le (lp.norm_le_of_forall_le (norm_nonneg f) fun a ↦
          (le_max_left ‖(f a).1‖ ‖(f a).2‖).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero f a))
        (lp.norm_le_of_forall_le (norm_nonneg f) fun a ↦
          (le_max_right ‖(f a).1‖ ‖(f a).2‖).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero f a)))
      (lp.norm_le_of_forall_le ((norm_nonneg f₁).trans (le_max_left _ _)) fun a ↦ max_le
        ((lp.norm_apply_le_norm ENNReal.top_ne_zero f₁ a).trans (le_max_left _ _))
        ((lp.norm_apply_le_norm ENNReal.top_ne_zero f₂ a).trans (le_max_right _ _)))

theorem inftyProdCodomainEquiv_def (α E F : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : lp (fun _ : α ↦ E × F) ⊤) :
    ((inftyProdCodomainEquiv (𝕜 := 𝕜) α E F f).1 : α → E) = (fun a ↦ (f a).1) ∧
      ((inftyProdCodomainEquiv (𝕜 := 𝕜) α E F f).2 : α → F) = (fun a ↦ (f a).2) := ⟨rfl, rfl⟩

@[simp, grind =] theorem inftyProdCodomainEquiv_fst_apply {α E F : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : lp (fun _ : α ↦ E × F) ⊤) (a : α) :
    (inftyProdCodomainEquiv (𝕜 := 𝕜) α E F f).1 a = (f a).1 := rfl

@[simp, grind =] theorem inftyProdCodomainEquiv_snd_apply {α E F : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : lp (fun _ : α ↦ E × F) ⊤) (a : α) :
    (inftyProdCodomainEquiv (𝕜 := 𝕜) α E F f).2 a = (f a).2 := rfl

@[simp, grind =] theorem inftyProdCodomainEquiv_symm_apply {α E F : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (p : lp (fun _ : α ↦ E) ⊤ × lp (fun _ : α ↦ F) ⊤) (a : α) :
    (inftyProdCodomainEquiv (𝕜 := 𝕜) α E F).symm p a = (p.1 a, p.2 a) := rfl

end ProdCodomain

section MapOperators

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Coordinatewise continuous linear map on $\ell_\infty(\alpha, -)$ over a nontrivially normed
field $\mathbb{K}$ induced by a continuous linear map $T : E \to_L[\mathbb{K}] F$. -/
noncomputable def inftyMapCLM (α : Type*) (T : E →L[𝕜] F) :
    lp (fun _ : α ↦ E) ⊤ →L[𝕜] lp (fun _ : α ↦ F) ⊤ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun a ↦ T (f a), memℓp_infty_of_forall_le (‖T‖ * ‖f‖) fun a ↦
        (T.le_opNorm (f a)).trans
          (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero f a)
            (norm_nonneg T))⟩
      map_add' := fun f₁ f₂ ↦ by ext a; exact T.map_add (f₁ a) (f₂ a)
      map_smul' := fun c f ↦ by ext a; exact T.map_smul c (f a) }
    ‖T‖
    (fun f ↦ lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg T) (norm_nonneg f)) fun a ↦
      (T.le_opNorm (f a)).trans
        (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero f a)
          (norm_nonneg T)))

theorem inftyMapCLM_def (α : Type*) (T : E →L[𝕜] F) (f : lp (fun _ : α ↦ E) ⊤) :
    (inftyMapCLM α T f : α → F) = fun a ↦ T (f a) := rfl

@[simp, grind =] theorem inftyMapCLM_apply (α : Type*) (T : E →L[𝕜] F)
    (f : lp (fun _ : α ↦ E) ⊤) (a : α) : inftyMapCLM α T f a = T (f a) := rfl

/-- Functoriality of `lp.inftyMapCLM` with respect to composition of continuous linear maps. -/
theorem inftyMapCLM_comp (α : Type*) {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (S : F →L[𝕜] G) (T : E →L[𝕜] F) :
    inftyMapCLM α (S.comp T) = (inftyMapCLM α S).comp (inftyMapCLM α T) := by ext _ _; rfl

/-- Coordinatewise continuous linear equivalence on $\ell_\infty(\alpha, -)$ over a nontrivially
normed field $\mathbb{K}$ induced by $e : E \simeq_L[\mathbb{K}] F$. -/
noncomputable def inftyMapContinuousLinearEquiv (α : Type*) (e : E ≃L[𝕜] F) :
    lp (fun _ : α ↦ E) ⊤ ≃L[𝕜] lp (fun _ : α ↦ F) ⊤ :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (inftyMapCLM α e.toContinuousLinearMap) (inftyMapCLM α e.symm.toContinuousLinearMap)
    (by ext g a; simp) (by ext f a; simp)

theorem inftyMapContinuousLinearEquiv_def (α : Type*) (e : E ≃L[𝕜] F) (f : lp (fun _ : α ↦ E) ⊤) :
    inftyMapContinuousLinearEquiv α e f = inftyMapCLM α e.toContinuousLinearMap f := rfl

@[simp, grind =] theorem inftyMapContinuousLinearEquiv_apply (α : Type*) (e : E ≃L[𝕜] F)
    (f : lp (fun _ : α ↦ E) ⊤) (a : α) : inftyMapContinuousLinearEquiv α e f a = e (f a) := rfl

@[simp, grind =] theorem inftyMapContinuousLinearEquiv_symm_apply (α : Type*) (e : E ≃L[𝕜] F)
    (g : lp (fun _ : α ↦ F) ⊤) (a : α) :
    (inftyMapContinuousLinearEquiv α e).symm g a = e.symm (g a) := rfl

/-- Functoriality of `lp.inftyMapContinuousLinearEquiv` with respect to equivalence composition. -/
theorem inftyMapContinuousLinearEquiv_trans (α : Type*) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (e₁ : E ≃L[𝕜] F) (e₂ : F ≃L[𝕜] G) :
    inftyMapContinuousLinearEquiv α (e₁.trans e₂) =
      (inftyMapContinuousLinearEquiv α e₁).trans (inftyMapContinuousLinearEquiv α e₂) := by
  ext _ _; rfl

end MapOperators

section MapIdentities

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

@[simp, grind =] theorem inftyMapCLM_id (α E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    inftyMapCLM α (ContinuousLinearMap.id 𝕜 E) = ContinuousLinearMap.id 𝕜 _ := by ext _ _; rfl

@[simp, grind =] theorem inftyMapContinuousLinearEquiv_refl (α E : Type*) [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : inftyMapContinuousLinearEquiv α (ContinuousLinearEquiv.refl 𝕜 E) =
      ContinuousLinearEquiv.refl 𝕜 _ := by ext _ _; rfl

end MapIdentities

section PelczynskiDecomposition

variable {𝕜 X Y A B : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup A] [NormedSpace 𝕜 A] [NormedAddCommGroup B] [NormedSpace 𝕜 B]

/-- Right-factor Pełczyński absorption equivalence $Y \simeq_L[\mathbb{K}] X \times Y$ over a
nontrivially normed field $\mathbb{K}$, induced by a direct-product decomposition
$Y \simeq_L[\mathbb{K}] X \times A$ and an $\ell_\infty$-stability isomorphism
$Y \simeq_L[\mathbb{K}] \ell_\infty(\mathbb{N}, Y)$. -/
noncomputable def pelczynskiAbsorbRightEquiv (eY : Y ≃L[𝕜] X × A)
    (eStab : Y ≃L[𝕜] lp (fun _ : ℕ ↦ Y) ⊤) : Y ≃L[𝕜] X × Y :=
  let eLY_XA : lp (fun _ : ℕ ↦ Y) ⊤ ≃L[𝕜] lp (fun _ : ℕ ↦ X) ⊤ × lp (fun _ : ℕ ↦ A) ⊤ :=
    (inftyMapContinuousLinearEquiv ℕ eY).trans
      (inftyProdCodomainEquiv (𝕜 := 𝕜) ℕ X A).toContinuousLinearEquiv
  eStab.trans <| eLY_XA.trans <|
    (((pelczynskiHeadSplitEquiv (𝕜 := 𝕜) X).toContinuousLinearEquiv).prodCongr
      (ContinuousLinearEquiv.refl 𝕜 (lp (fun _ : ℕ ↦ A) ⊤))).trans <|
      (ContinuousLinearEquiv.prodAssoc 𝕜 X (lp (fun _ : ℕ ↦ X) ⊤) (lp (fun _ : ℕ ↦ A) ⊤)).trans <|
        (ContinuousLinearEquiv.refl 𝕜 X).prodCongr (eLY_XA.symm.trans eStab.symm)

theorem pelczynskiAbsorbRightEquiv_def (eY : Y ≃L[𝕜] X × A) (eStab : Y ≃L[𝕜] lp (fun _ : ℕ ↦ Y) ⊤) :
    pelczynskiAbsorbRightEquiv eY eStab =
      let eLY_XA := (inftyMapContinuousLinearEquiv ℕ eY).trans
        (inftyProdCodomainEquiv (𝕜 := 𝕜) ℕ X A).toContinuousLinearEquiv
      eStab.trans (eLY_XA.trans
        ((((pelczynskiHeadSplitEquiv (𝕜 := 𝕜) X).toContinuousLinearEquiv).prodCongr
          (ContinuousLinearEquiv.refl 𝕜 (lp (fun _ : ℕ ↦ A) ⊤))).trans
          ((ContinuousLinearEquiv.prodAssoc 𝕜 X (lp (fun _ : ℕ ↦ X) ⊤)
            (lp (fun _ : ℕ ↦ A) ⊤)).trans
            ((ContinuousLinearEquiv.refl 𝕜 X).prodCongr (eLY_XA.symm.trans eStab.symm))))) := rfl

@[simp, grind =] theorem pelczynskiAbsorbRightEquiv_fst (eY : Y ≃L[𝕜] X × A)
    (eStab : Y ≃L[𝕜] lp (fun _ : ℕ ↦ Y) ⊤) (y : Y) :
    (pelczynskiAbsorbRightEquiv eY eStab y).1 = (eY (eStab y 0)).1 := rfl

/-- Explicit formula for the second component `(pelczynskiAbsorbRightEquiv eY eStab y).2`. -/
theorem pelczynskiAbsorbRightEquiv_snd (eY : Y ≃L[𝕜] X × A)
    (eStab : Y ≃L[𝕜] lp (fun _ : ℕ ↦ Y) ⊤) (y : Y) :
    (pelczynskiAbsorbRightEquiv eY eStab y).2 =
      eStab.symm ((inftyMapContinuousLinearEquiv ℕ eY).symm
        ((inftyProdCodomainEquiv (𝕜 := 𝕜) ℕ X A).symm
          ((pelczynskiHeadSplitEquiv (𝕜 := 𝕜) X
            (inftyProdCodomainEquiv (𝕜 := 𝕜) ℕ X A
              (inftyMapContinuousLinearEquiv ℕ eY (eStab y))).1).2,
           (inftyProdCodomainEquiv (𝕜 := 𝕜) ℕ X A
             (inftyMapContinuousLinearEquiv ℕ eY (eStab y))).2))) := rfl

@[simp, grind =] theorem pelczynskiAbsorbRightEquiv_snd_eStab_apply (eY : Y ≃L[𝕜] X × A)
    (eStab : Y ≃L[𝕜] lp (fun _ : ℕ ↦ Y) ⊤) (y : Y) (n : ℕ) :
    eStab (pelczynskiAbsorbRightEquiv eY eStab y).2 n =
      eY.symm ((eY (eStab y (n + 1))).1, (eY (eStab y n)).2) := by
  rw [pelczynskiAbsorbRightEquiv_snd, ContinuousLinearEquiv.apply_symm_apply]; rfl

private lemma pelczynskiAbsorbRightEquiv_symm_eStab_apply (eY : Y ≃L[𝕜] X × A)
    (eStab : Y ≃L[𝕜] lp (fun _ : ℕ ↦ Y) ⊤) (p : X × Y) (k : ℕ) :
    eStab ((pelczynskiAbsorbRightEquiv eY eStab).symm p) k =
      eY.symm ((pelczynskiHeadSplitEquiv (𝕜 := 𝕜) X).symm
        (p.1, (inftyProdCodomainEquiv (𝕜 := 𝕜) ℕ X A
          (inftyMapContinuousLinearEquiv ℕ eY (eStab p.2))).1) k, (eY (eStab p.2 k)).2) := by
  simp only [pelczynskiAbsorbRightEquiv_def, ContinuousLinearEquiv.symm_trans_apply,
    ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.prodCongr_symm,
    ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.refl_apply, eStab.apply_symm_apply,
    inftyMapContinuousLinearEquiv_symm_apply]; rfl

@[simp, grind =] theorem pelczynskiAbsorbRightEquiv_symm_eStab_zero (eY : Y ≃L[𝕜] X × A)
    (eStab : Y ≃L[𝕜] lp (fun _ : ℕ ↦ Y) ⊤) (p : X × Y) :
    eStab ((pelczynskiAbsorbRightEquiv eY eStab).symm p) 0 = eY.symm (p.1, (eY (eStab p.2 0)).2) :=
  pelczynskiAbsorbRightEquiv_symm_eStab_apply eY eStab p 0

@[simp, grind =] theorem pelczynskiAbsorbRightEquiv_symm_eStab_succ (eY : Y ≃L[𝕜] X × A)
    (eStab : Y ≃L[𝕜] lp (fun _ : ℕ ↦ Y) ⊤) (p : X × Y) (n : ℕ) :
    eStab ((pelczynskiAbsorbRightEquiv eY eStab).symm p) (n + 1) =
      eY.symm ((eY (eStab p.2 n)).1, (eY (eStab p.2 (n + 1))).2) :=
  pelczynskiAbsorbRightEquiv_symm_eStab_apply eY eStab p (n + 1)

/-- Left-factor Pełczyński absorption equivalence $X \simeq_L[\mathbb{K}] X \times Y$ over a
nontrivially normed field $\mathbb{K}$, induced by a direct-product decomposition
$X \simeq_L[\mathbb{K}] Y \times B$ and an $\ell_\infty$-stability isomorphism
$Y \simeq_L[\mathbb{K}] \ell_\infty(\mathbb{N}, Y)$. -/
noncomputable def pelczynskiAbsorbLeftEquiv (eX : X ≃L[𝕜] Y × B)
    (eStab : Y ≃L[𝕜] lp (fun _ : ℕ ↦ Y) ⊤) : X ≃L[𝕜] X × Y :=
  eX.trans <| (eStab.prodCongr (ContinuousLinearEquiv.refl 𝕜 B)).trans <|
    (((pelczynskiHeadSplitEquiv (𝕜 := 𝕜) Y).toContinuousLinearEquiv).prodCongr
      (ContinuousLinearEquiv.refl 𝕜 B)).trans <|
      (ContinuousLinearEquiv.prodAssoc 𝕜 Y (lp (fun _ : ℕ ↦ Y) ⊤) B).trans <|
        ((ContinuousLinearEquiv.refl 𝕜 Y).prodCongr
          (ContinuousLinearEquiv.prodComm 𝕜 (lp (fun _ : ℕ ↦ Y) ⊤) B)).trans <|
          (ContinuousLinearEquiv.prodAssoc 𝕜 Y B (lp (fun _ : ℕ ↦ Y) ⊤)).symm.trans <|
            eX.symm.prodCongr eStab.symm

theorem pelczynskiAbsorbLeftEquiv_def (eX : X ≃L[𝕜] Y × B) (eStab : Y ≃L[𝕜] lp (fun _ : ℕ ↦ Y) ⊤) :
    pelczynskiAbsorbLeftEquiv eX eStab =
      eX.trans ((eStab.prodCongr (ContinuousLinearEquiv.refl 𝕜 B)).trans
        ((((pelczynskiHeadSplitEquiv (𝕜 := 𝕜) Y).toContinuousLinearEquiv).prodCongr
          (ContinuousLinearEquiv.refl 𝕜 B)).trans
          ((ContinuousLinearEquiv.prodAssoc 𝕜 Y (lp (fun _ : ℕ ↦ Y) ⊤) B).trans
            (((ContinuousLinearEquiv.refl 𝕜 Y).prodCongr
              (ContinuousLinearEquiv.prodComm 𝕜 (lp (fun _ : ℕ ↦ Y) ⊤) B)).trans
              ((ContinuousLinearEquiv.prodAssoc 𝕜 Y B (lp (fun _ : ℕ ↦ Y) ⊤)).symm.trans
                (eX.symm.prodCongr eStab.symm)))))) := rfl

@[simp, grind =] theorem pelczynskiAbsorbLeftEquiv_fst (eX : X ≃L[𝕜] Y × B)
    (eStab : Y ≃L[𝕜] lp (fun _ : ℕ ↦ Y) ⊤) (x : X) :
    (pelczynskiAbsorbLeftEquiv eX eStab x).1 = eX.symm (eStab (eX x).1 0, (eX x).2) := rfl

@[simp, grind =] theorem pelczynskiAbsorbLeftEquiv_snd (eX : X ≃L[𝕜] Y × B)
    (eStab : Y ≃L[𝕜] lp (fun _ : ℕ ↦ Y) ⊤) (x : X) :
    (pelczynskiAbsorbLeftEquiv eX eStab x).2 =
      eStab.symm ((pelczynskiHeadSplitEquiv (𝕜 := 𝕜) Y (eStab (eX x).1)).2) := rfl

@[simp, grind =] theorem pelczynskiAbsorbLeftEquiv_symm_apply (eX : X ≃L[𝕜] Y × B)
    (eStab : Y ≃L[𝕜] lp (fun _ : ℕ ↦ Y) ⊤) (p : X × Y) :
    (pelczynskiAbsorbLeftEquiv eX eStab).symm p =
      eX.symm (eStab.symm ((pelczynskiHeadSplitEquiv (𝕜 := 𝕜) Y).symm
        ((eX p.1).1, eStab p.2)), (eX p.1).2) := by simp [pelczynskiAbsorbLeftEquiv_def]

/-- Given direct-product continuous linear equivalences $Y \simeq_L[\mathbb{K}] X \times A$ and
$X \simeq_L[\mathbb{K}] Y \times B$ together with an $\ell_\infty$-stability isomorphism
$Y \simeq_L[\mathbb{K}] \ell_\infty(\mathbb{N}, Y)$ over a nontrivially normed field $\mathbb{K}$,
Pełczyński's decomposition constructs an explicit continuous linear equivalence
$X \simeq_L[\mathbb{K}] Y$. -/
noncomputable def pelczynskiDirectSumEquiv (eY : Y ≃L[𝕜] X × A) (eX : X ≃L[𝕜] Y × B)
    (eStab : Y ≃L[𝕜] lp (fun _ : ℕ ↦ Y) ⊤) : X ≃L[𝕜] Y :=
  (pelczynskiAbsorbLeftEquiv eX eStab).trans (pelczynskiAbsorbRightEquiv eY eStab).symm

theorem pelczynskiDirectSumEquiv_def (eY : Y ≃L[𝕜] X × A) (eX : X ≃L[𝕜] Y × B)
    (eStab : Y ≃L[𝕜] lp (fun _ : ℕ ↦ Y) ⊤) :
    pelczynskiDirectSumEquiv eY eX eStab =
      (pelczynskiAbsorbLeftEquiv eX eStab).trans (pelczynskiAbsorbRightEquiv eY eStab).symm := rfl

@[simp, grind =] theorem pelczynskiDirectSumEquiv_apply (eY : Y ≃L[𝕜] X × A) (eX : X ≃L[𝕜] Y × B)
    (eStab : Y ≃L[𝕜] lp (fun _ : ℕ ↦ Y) ⊤) (x : X) :
    pelczynskiDirectSumEquiv eY eX eStab x =
      (pelczynskiAbsorbRightEquiv eY eStab).symm (pelczynskiAbsorbLeftEquiv eX eStab x) := rfl

@[simp, grind =] theorem pelczynskiDirectSumEquiv_symm_apply (eY : Y ≃L[𝕜] X × A)
    (eX : X ≃L[𝕜] Y × B) (eStab : Y ≃L[𝕜] lp (fun _ : ℕ ↦ Y) ⊤) (y : Y) :
    (pelczynskiDirectSumEquiv eY eX eStab).symm y =
      (pelczynskiAbsorbLeftEquiv eX eStab).symm (pelczynskiAbsorbRightEquiv eY eStab y) := rfl

/-- **Pełczyński's Decomposition Theorem**: over a nontrivially normed field $\mathbb{K}$, if
normed spaces $X$ and $Y$ embed isomorphically as complemented subspaces of each other and
$Y \simeq_L[\mathbb{K}] \ell_\infty(\mathbb{N}, Y)$, then $X$ and $Y$ are topologically linearly
isomorphic via a `ContinuousLinearEquiv`. -/
theorem nonempty_continuousLinearEquiv_of_pelczynski
    (hXY : ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 X Y)
    (hYX : ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 Y X)
    (hStab : Nonempty (Y ≃L[𝕜] lp (fun _ : ℕ ↦ Y) ⊤)) : Nonempty (X ≃L[𝕜] Y) := by
  obtain ⟨JX, RX, -, ⟨eY⟩⟩ := hXY.exists_continuousLinearEquiv_prod
  obtain ⟨JY, RY, -, ⟨eX⟩⟩ := hYX.exists_continuousLinearEquiv_prod; obtain ⟨eStab⟩ := hStab
  exact ⟨pelczynskiDirectSumEquiv eY eX eStab⟩

end PelczynskiDecomposition

end lp
