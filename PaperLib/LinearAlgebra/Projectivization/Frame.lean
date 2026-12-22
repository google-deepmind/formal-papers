module

public import PaperLib.LinearAlgebra.GeneralLinearGroup.ScalarCenter
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Projectivization.Collinear
public import Mathlib.LinearAlgebra.Projectivization.Independence

import TauCeti.LinearAlgebra.Projectivization.Action

/-!
# Projective Equivalences, Faithful $\mathrm{PGL}_K(V)$ Action, and Projective Frames

This module develops semilinear and linear projective equivalences, $m$-general position,
projective frames, and the faithful, regularly transitive action of $\mathrm{PGL}_K(V)$ on frames:
`semilinearMapEquiv` and `mapEquiv`; `InGeneralPosition` ($m = 0, 1, 2$, monotonicity, invariance);
descent and faithfulness of `LinearMap.ProjGenLinGroup K V` and `Matrix.ProjGenLinGroup ι K`;
`IsFrameLift`, `IsProjectiveFrame`, `stdProjectiveFrame`, `IsFrameLift.deletedBasis`,
$\dim_K(V) + 1 = |\iota|$, and `isProjectiveFrame_of_deletedBasis`; homothety uniqueness, scalar
rigidity, regular transitivity of $\mathrm{PGL}_K(V)$, and $\mathbb{Q}$-separation witnesses.

## Main declarations

- `Projectivization.semilinearMapEquiv`, `Projectivization.mapEquiv`,
  `Projectivization.InGeneralPosition`, `Projectivization.inGeneralPosition_two_iff_injective`
- `Projectivization.instMulActionProjGenLinGroup`, `Projectivization.projGenLinGroup_mk_smul`,
  `Projectivization.instFaithfulSMulProjGenLinGroup`,
  `Projectivization.instFaithfulSMulMatrixProjGenLinGroup`
- `Projectivization.IsFrameLift`, `Projectivization.IsProjectiveFrame`,
  `Projectivization.stdFrameVec`, `Projectivization.stdProjectiveFrame`,
  `Projectivization.IsFrameLift.deletedBasis`, `Projectivization.isProjectiveFrame_of_deletedBasis`
- `Projectivization.existsUnique_units_smul_of_isFrameLift`,
  `Projectivization.exists_linearEquiv_comp_eq_of_isProjectiveFrame`,
  `Projectivization.existsUnique_units_smul_linearEquiv_of_isProjectiveFrame`,
  `Projectivization.existsUnique_projGenLinGroup_smul_eq_of_isProjectiveFrame`,
  `Projectivization.planarCollinearFamily`
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

/-! ### Semilinear and Linear Projective Equivalences -/

section SemilinearMapEquiv

variable {K L M V W U : Type*} [DivisionRing K] [DivisionRing L] [DivisionRing M]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W] [AddCommGroup U] [Module M U]

/-- Projective equivalence $\mathbb{P}_K(V) \simeq \mathbb{P}_L(W)$ from $e : V \simeq_\sigma W$. -/
def semilinearMapEquiv {σ : K →+* L} {τ : L →+* K}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : V ≃ₛₗ[σ] W) : ℙ K V ≃ ℙ L W where
  toFun := map e.toLinearMap e.injective
  invFun := map e.symm.toLinearMap e.symm.injective
  left_inv p := by induction p using ind with | h v hv => simp [map_mk]
  right_inv q := by induction q using ind with | h w hw => simp [map_mk]

/-- Explicit unfolding of `semilinearMapEquiv` in terms of `Projectivization.map`. -/
theorem semilinearMapEquiv_def {σ : K →+* L} {τ : L →+* K}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : V ≃ₛₗ[σ] W) :
    (semilinearMapEquiv e : ℙ K V → ℙ L W) = map e.toLinearMap e.injective ∧
      ((semilinearMapEquiv e).symm : ℙ L W → ℙ K V) = map e.symm.toLinearMap e.symm.injective :=
  ⟨rfl, rfl⟩

/-- Evaluating `semilinearMapEquiv e` applies `Projectivization.map e.toLinearMap`. -/
@[simp, grind =] theorem semilinearMapEquiv_apply {σ : K →+* L} {τ : L →+* K}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : V ≃ₛₗ[σ] W) (p : ℙ K V) :
    semilinearMapEquiv e p = map e.toLinearMap e.injective p := rfl

/-- Evaluating `semilinearMapEquiv e` on a point `mk K v hv` yields `mk L (e v) _`. -/
theorem semilinearMapEquiv_mk {σ : K →+* L} {τ : L →+* K}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : V ≃ₛₗ[σ] W) (v : V) (hv : v ≠ 0) :
    semilinearMapEquiv e (mk K v hv) = mk L (e v) (map_zero e ▸ e.injective.ne hv) := rfl

/-- The inverse of `semilinearMapEquiv e` is `semilinearMapEquiv e.symm`. -/
@[simp] theorem semilinearMapEquiv_symm {σ : K →+* L} {τ : L →+* K}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : V ≃ₛₗ[σ] W) :
    (semilinearMapEquiv e).symm = semilinearMapEquiv e.symm := rfl

/-- The identity linear equivalence induces the identity projective equivalence. -/
@[simp] theorem semilinearMapEquiv_refl :
    semilinearMapEquiv (LinearEquiv.refl K V) = Equiv.refl (ℙ K V) :=
  Equiv.ext (congrFun map_id)

/-- Diagram-order composition law for `semilinearMapEquiv`. -/
theorem semilinearMapEquiv_trans {σ₁₂ : K →+* L} {σ₂₁ : L →+* K} {σ₂₃ : L →+* M}
    {σ₃₂ : M →+* L} {σ₁₃ : K →+* M} {σ₃₁ : M →+* K} [RingHomInvPair σ₁₂ σ₂₁]
    [RingHomInvPair σ₂₁ σ₁₂] [RingHomInvPair σ₂₃ σ₃₂] [RingHomInvPair σ₃₂ σ₂₃]
    [RingHomInvPair σ₁₃ σ₃₁] [RingHomInvPair σ₃₁ σ₁₃] [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃]
    [RingHomCompTriple σ₃₂ σ₂₁ σ₃₁] (e₁ : V ≃ₛₗ[σ₁₂] W) (e₂ : W ≃ₛₗ[σ₂₃] U) :
    semilinearMapEquiv (e₁.trans e₂) = (semilinearMapEquiv e₁).trans (semilinearMapEquiv e₂) :=
  Equiv.ext (ind fun _ _ ↦ rfl)

end SemilinearMapEquiv

section MapEquiv

variable {K V W U : Type*} [DivisionRing K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]

/-- Projective equivalence $\mathbb{P}_K(V) \simeq \mathbb{P}_K(W)$ from $e : V \simeq_K W$. -/
def mapEquiv (e : V ≃ₗ[K] W) : ℙ K V ≃ ℙ K W := semilinearMapEquiv e

/-- Explicit unfolding of `mapEquiv` as the $K$-linear specialization of `semilinearMapEquiv`. -/
theorem mapEquiv_def (e : V ≃ₗ[K] W) : mapEquiv e = semilinearMapEquiv e := rfl

/-- Evaluating `mapEquiv e` applies `Projectivization.map e.toLinearMap`. -/
@[simp, grind =] theorem mapEquiv_apply (e : V ≃ₗ[K] W) (p : ℙ K V) :
    mapEquiv e p = map e.toLinearMap e.injective p := rfl

/-- Evaluating `mapEquiv e` on a point `mk K v hv` yields `mk K (e v) _`. -/
theorem mapEquiv_mk (e : V ≃ₗ[K] W) (v : V) (hv : v ≠ 0) :
    mapEquiv e (mk K v hv) = mk K (e v) (map_zero e ▸ e.injective.ne hv) := rfl

/-- The inverse of `mapEquiv e` is `mapEquiv e.symm`. -/
@[simp] theorem mapEquiv_symm (e : V ≃ₗ[K] W) : (mapEquiv e).symm = mapEquiv e.symm := rfl

/-- The identity $K$-linear equivalence induces the identity projective equivalence. -/
@[simp] theorem mapEquiv_refl : mapEquiv (LinearEquiv.refl K V) = Equiv.refl (ℙ K V) :=
  semilinearMapEquiv_refl

/-- Diagram-order composition law for `mapEquiv` along composable $K$-linear equivalences. -/
@[simp] theorem mapEquiv_trans (e₁ : V ≃ₗ[K] W) (e₂ : W ≃ₗ[K] U) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) :=
  semilinearMapEquiv_trans e₁ e₂

end MapEquiv

/-! ### General Position in Projective Space -/

section InGeneralPosition

variable {K L V W ι κ : Type*} [DivisionRing K] [DivisionRing L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

private lemma linearIndependent_of_subsingleton {w : κ → V} [Subsingleton κ]
    (hw : ∀ k, w k ≠ 0) : LinearIndependent K w := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hs : s = {i} := by
    ext j
    exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim j i),
      fun hj ↦ Finset.mem_singleton.mp hj ▸ hi⟩
  subst hs; simp only [Finset.sum_singleton, smul_eq_zero] at hg
  exact hg.resolve_right (hw i)

/-- $f : \iota \to \mathbb{P}_K(V)$ has $m$-general position if $\le m$-subsets are independent. -/
def InGeneralPosition (m : ℕ) (f : ι → ℙ K V) : Prop :=
  ∀ s : Finset ι, s.card ≤ m → Independent (fun i : s ↦ f i.val)

/-- Explicit unfolding of `InGeneralPosition`. -/
theorem inGeneralPosition_def (m : ℕ) (f : ι → ℙ K V) :
    InGeneralPosition m f = ∀ s : Finset ι, s.card ≤ m → Independent (fun i : s ↦ f i.val) := rfl

/-- Characterization of `InGeneralPosition` by projective independence of every subset of size
at most $m$. -/
@[grind =] theorem inGeneralPosition_iff {m : ℕ} {f : ι → ℙ K V} :
    InGeneralPosition m f ↔ ∀ s : Finset ι, s.card ≤ m → Independent (fun i : s ↦ f i.val) :=
      Iff.rfl

/-- Every family of projective points is in $0$-general position. -/
@[simp] theorem inGeneralPosition_zero (f : ι → ℙ K V) : InGeneralPosition 0 f := fun s hs ↦ by
  have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
  subst hs0; exact independent_iff.mpr linearIndependent_empty_type

/-- Every family of projective points is in $1$-general position. -/
@[simp] theorem inGeneralPosition_one (f : ι → ℙ K V) : InGeneralPosition 1 f := by
  intro s hs
  have : Subsingleton s :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (Finset.card_le_one_iff.mp hs ha hb)⟩
  exact independent_iff.mpr (linearIndependent_of_subsingleton fun k ↦ rep_ne_zero (f k.val))

/-- A family of projective points is in $2$-general position if and only if it is injective. -/
theorem inGeneralPosition_two_iff_injective {f : ι → ℙ K V} :
    InGeneralPosition 2 f ↔ Function.Injective f := by
  classical
  refine ⟨fun h i j hij ↦ ?_, fun hinj s hs ↦ ?_⟩
  · by_contra hne
    have hind := independent_iff.mp (h {i, j} Finset.card_le_two)
    let p : Fin 2 → ({i, j} : Finset ι) :=
      ![⟨i, Finset.mem_insert_self i {j}⟩, ⟨j, by simp⟩]
    have hp : Function.Injective p := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;>
        first | rfl | exact absurd (congrArg Subtype.val hab) hne |
          exact absurd (congrArg Subtype.val hab).symm hne
    refine linearIndependent_pair_iff_ne.mp ?_ hij
    convert hind.comp p hp using 1; ext k; fin_cases k <;> rfl
  · by_cases hs1 : s.card ≤ 1
    · exact inGeneralPosition_one f s hs1
    · rw [independent_iff]
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (by omega : s.card = 2)
      have hpair := linearIndependent_pair_iff_ne.mpr fun h ↦ hab (hinj h)
      let e : ({a, b} : Finset ι) → Fin 2 := fun x ↦ if x.val = a then 0 else 1
      have he : Function.Injective e := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy; apply Subtype.ext
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | rfl | (exfalso; simp [e, hab.symm] at hxy)
      convert hpair.comp e he using 1; ext ⟨x, hx⟩
      rcases Finset.mem_insert.mp hx with rfl | hxb
      · simp [e]
      · simp [e, Finset.mem_singleton.mp hxb, hab.symm]

/-- Monotonicity of `InGeneralPosition` in the cardinality bound $m$. -/
theorem InGeneralPosition.mono {m n : ℕ} {f : ι → ℙ K V}
    (hmn : m ≤ n) (hf : InGeneralPosition n f) : InGeneralPosition m f :=
  fun s hs ↦ hf s (hs.trans hmn)

/-- Projective independence is preserved by injective semilinear maps over ring isomorphisms. -/
theorem Independent.semilinearMap {σ : K →+* L} {τ : L →+* K} [RingHomInvPair σ τ]
    {f : ι → ℙ K V} (hf : Independent f) (g : V →ₛₗ[σ] W) (hg : Function.Injective g) :
    Independent (Projectivization.map g hg ∘ f) := by
  rcases hf with ⟨v, hv, hli⟩
  refine Independent.mk (fun i ↦ g (v i)) (fun i ↦ map_zero g ▸ hg.ne (hv i)) ?_
  rw [linearIndependent_iff'] at hli ⊢
  intro s c hc i hi
  have h0 : ∑ j ∈ s, τ (c j) • v j = 0 := hg <| by
    rw [map_zero, map_sum]; simpa [g.map_smulₛₗ, RingHomInvPair.comp_apply_eq₂] using hc
  simpa [RingHomInvPair.comp_apply_eq₂] using congrArg σ (hli s (fun j ↦ τ (c j)) h0 i hi)

/-- Projective independence is preserved by injective $K$-linear maps. -/
theorem Independent.map {V' : Type*} [AddCommGroup V'] [Module K V']
    {f : ι → ℙ K V} (hf : Independent f) (g : V →ₗ[K] V') (hg : Function.Injective g) :
    Independent (Projectivization.map g hg ∘ f) := hf.semilinearMap g hg

/-- Projective independence is invariant under precomposition with an injective reindexing. -/
theorem Independent.comp_injective {f : ι → ℙ K V} (hf : Independent f)
    {h : κ → ι} (hh : Function.Injective h) : Independent (f ∘ h) :=
  independent_iff.mpr ((independent_iff.mp hf).comp h hh)

/-- Injective semilinear maps over ring isomorphisms preserve `InGeneralPosition`. -/
theorem InGeneralPosition.semilinearMap {σ : K →+* L} {τ : L →+* K} [RingHomInvPair σ τ]
    {m : ℕ} {f : ι → ℙ K V} (hf : InGeneralPosition m f)
    (g : V →ₛₗ[σ] W) (hg : Function.Injective g) :
    InGeneralPosition m (Projectivization.map g hg ∘ f) :=
  fun s hs ↦ (hf s hs).semilinearMap g hg

/-- Injective $K$-linear maps preserve $m$-general position. -/
theorem InGeneralPosition.map {V' : Type*} [AddCommGroup V'] [Module K V']
    {m : ℕ} {f : ι → ℙ K V} (hf : InGeneralPosition m f)
    (g : V →ₗ[K] V') (hg : Function.Injective g) :
    InGeneralPosition m (Projectivization.map g hg ∘ f) := hf.semilinearMap g hg

/-- Post-composition with `semilinearMapEquiv e` preserves and reflects `InGeneralPosition`. -/
@[simp] theorem inGeneralPosition_semilinearMapEquiv_comp_iff {σ : K →+* L} {τ : L →+* K}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : V ≃ₛₗ[σ] W) {m : ℕ} {f : ι → ℙ K V} :
    InGeneralPosition m (semilinearMapEquiv e ∘ f) ↔ InGeneralPosition m f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.semilinearMap e.toLinearMap e.injective⟩
  convert h.semilinearMap e.symm.toLinearMap e.symm.injective using 1
  ext i; exact ((semilinearMapEquiv e).symm_apply_apply (f i)).symm

/-- Post-composition with `mapEquiv e` preserves and reflects `InGeneralPosition`. -/
@[simp] theorem inGeneralPosition_mapEquiv_comp_iff {V' : Type*} [AddCommGroup V'] [Module K V']
    (e : V ≃ₗ[K] V') {m : ℕ} {f : ι → ℙ K V} :
    InGeneralPosition m (mapEquiv e ∘ f) ↔ InGeneralPosition m f :=
  inGeneralPosition_semilinearMapEquiv_comp_iff e

/-- Pre-composition with an injection $\kappa \to \iota$ preserves $m$-general position. -/
theorem InGeneralPosition.comp_injective {m : ℕ} {f : ι → ℙ K V}
    (hf : InGeneralPosition m f) {h : κ → ι} (hh : Function.Injective h) :
    InGeneralPosition m (f ∘ h) := fun s hs ↦
  let emb : Function.Embedding κ ι := ⟨h, hh⟩
  (hf (s.map emb) (by simpa using hs)).comp_injective
    (h := fun x : s ↦ ⟨h x.val, Finset.mem_map_of_mem emb x.property⟩)
    (fun x y hxy ↦ Subtype.ext (hh (congrArg Subtype.val hxy)))

/-- Pre-composition with $\kappa \hookrightarrow \iota$ preserves `InGeneralPosition`. -/
theorem InGeneralPosition.comp_embedding {m : ℕ} {f : ι → ℙ K V}
    (hf : InGeneralPosition m f) (h : κ ↪ ι) : InGeneralPosition m (f ∘ h) :=
  hf.comp_injective h.injective

/-- Reindexing along an equivalence $\kappa \simeq \iota$ preserves and reflects
`InGeneralPosition`. -/
@[simp] theorem inGeneralPosition_comp_equiv_iff (e : κ ≃ ι) {m : ℕ} {f : ι → ℙ K V} :
    InGeneralPosition m (f ∘ e) ↔ InGeneralPosition m f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_injective e.injective⟩
  convert h.comp_injective e.symm.injective using 1; ext i; simp

end InGeneralPosition

/-! ### Descent and Faithfulness of $\mathrm{PGL}_K(V)$ on $\mathbb{P}_K(V)$ -/

section PGLAction

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Descended left action of `LinearMap.ProjGenLinGroup K V` on `ℙ K V` over a field $K$. -/
instance instMulActionProjGenLinGroup :
    MulAction (LinearMap.ProjGenLinGroup K V) (ℙ K V) :=
  MulAction.ofEndHom <| LinearMap.ProjGenLinGroup.liftOfFree MulAction.toEndHom <|
    MonoidHom.ext fun u ↦ funext fun p ↦ by
      induction p using ind with | h v hv =>
      change LinearMap.GeneralLinearGroup.scalar K V u • mk K v hv = mk K v hv
      rw [smul_mk]; exact (mk_eq_mk_iff K _ _ _ hv).mpr ⟨u, rfl⟩

/-- The descended action of `LinearMap.ProjGenLinGroup.mk K V g` agrees with the action of `g`. -/
@[simp, grind =]
theorem projGenLinGroup_mk_smul (g : LinearMap.GeneralLinearGroup K V) (p : ℙ K V) :
    LinearMap.ProjGenLinGroup.mk K V g • p = g • p := rfl

/-- Faithfulness of `LinearMap.ProjGenLinGroup K V` on `ℙ K V` for every $K$-vector space $V$. -/
instance instFaithfulSMulProjGenLinGroup :
    FaithfulSMul (LinearMap.ProjGenLinGroup K V) (ℙ K V) where
  eq_of_smul_eq_smul {g₁ g₂} h := by
    induction g₁ using LinearMap.ProjGenLinGroup.induction_on with | hmk e₁ =>
    induction g₂ using LinearMap.ProjGenLinGroup.induction_on with | hmk e₂ =>
    have hfix : ∀ p : ℙ K V, (e₁ * e₂⁻¹) • p = p := fun p ↦ by
      have hp := h (e₂⁻¹ • p)
      simp only [projGenLinGroup_mk_smul, mul_smul] at hp ⊢
      simpa [smul_inv_smul] using hp
    obtain ⟨c, hc⟩ :=
      (TauCeti.Projectivization.forall_smul_eq_iff_exists_smul (e₁ * e₂⁻¹)).mp hfix
    rcases subsingleton_or_nontrivial V with hsub | hnt
    · have : Subsingleton (LinearMap.GeneralLinearGroup K V) :=
        (LinearMap.GeneralLinearGroup.generalLinearEquiv K V).toEquiv.subsingleton
      exact congrArg (LinearMap.ProjGenLinGroup.mk K V) (Subsingleton.elim e₁ e₂)
    · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
      have hc₀ : c ≠ 0 := fun hr ↦
        ((smul_ne_zero_iff_ne (e₁ * e₂⁻¹)).mpr hv₀) (by simpa [hr] using hc v₀)
      refine LinearMap.ProjGenLinGroup.mk_eq_mk_iff_exists_scalar.mpr ⟨Units.mk0 c hc₀, ?_⟩
      have hmul : e₁ * e₂⁻¹ = LinearMap.GeneralLinearGroup.scalar K V (Units.mk0 c hc₀) := by
        ext v; exact hc v
      calc e₁ = (e₁ * e₂⁻¹) * e₂ := by group
        _ = LinearMap.GeneralLinearGroup.scalar K V (Units.mk0 c hc₀) * e₂ := by rw [hmul]

/-- Faithfulness of `Matrix.ProjGenLinGroup ι K` on `ℙ K (ι → K)` over a field $K$. -/
instance instFaithfulSMulMatrixProjGenLinGroup {ι : Type*} [Fintype ι] [DecidableEq ι] :
    FaithfulSMul (Matrix.ProjGenLinGroup ι K) (ℙ K (ι → K)) where
  eq_of_smul_eq_smul {g₁ g₂} h := by
    induction g₁ using Matrix.ProjGenLinGroup.induction_on with | mk m₁ =>
    induction g₂ using Matrix.ProjGenLinGroup.induction_on with | mk m₂ =>
    have hfix : ∀ p : ℙ K (ι → K), (m₂⁻¹ * m₁) • p = p := fun p ↦ by
      have hp : m₁ • p = m₂ • p := by
        induction p using ind with | h v hv =>
        have hmk := h (mk K v hv)
        rwa [PGL.mk_smul_mk, PGL.mk_smul_mk, ← smul_mk, ← smul_mk] at hmk
      rw [mul_smul, hp, inv_smul_smul]
    obtain ⟨c, hc⟩ :=
      (TauCeti.Projectivization.forall_smul_eq_iff_exists_smul (m₂⁻¹ * m₁)).mp hfix
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      have : Subsingleton (Matrix.ProjGenLinGroup ι K) :=
        Matrix.ProjGenLinGroup.mk_surjective.subsingleton
      exact Subsingleton.elim _ _
    | inr hne =>
      obtain ⟨i₀⟩ := hne
      have hc₀ : c ≠ 0 := fun hr ↦
        ((smul_ne_zero_iff_ne (m₂⁻¹ * m₁)).mpr (by simp : (Pi.single i₀ (1 : K) : ι → K) ≠ 0))
          (by simpa [hr] using hc (Pi.single i₀ 1))
      have hm : m₂⁻¹ * m₁ = Matrix.GeneralLinearGroup.scalar ι (Units.mk0 c hc₀) := by
        apply Units.ext; ext i j
        have hj : ((m₂⁻¹ * m₁).val.mulVec (Pi.single j 1)) i = (c • (Pi.single j 1 : ι → K)) i :=
          congrFun (hc (Pi.single j 1)) i
        simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, Pi.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero] at hj
        simpa [Matrix.GeneralLinearGroup.coe_scalar, Matrix.diagonal_apply, eq_comm] using hj
      refine Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨(Units.mk0 c hc₀)⁻¹, ?_⟩
      have hcomm : Matrix.GeneralLinearGroup.scalar ι (Units.mk0 c hc₀) *
          Matrix.GeneralLinearGroup.scalar ι (Units.mk0 c hc₀)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel, map_one]
      calc m₁ * Matrix.GeneralLinearGroup.scalar ι (Units.mk0 c hc₀)⁻¹
        _ = m₂ * ((m₂⁻¹ * m₁) * Matrix.GeneralLinearGroup.scalar ι (Units.mk0 c hc₀)⁻¹) := by group
        _ = m₂ := by rw [hm, hcomm, mul_one]

end PGLAction

/-! ### Frame Lifts, Projective Frames, and the Standard Projective Frame -/

section StandardFrame

/-- Standard frame lift in $K^{n+1}$: `k.castSucc ↦ e_k` and `Fin.last (n + 1) ↦ -1`. -/
def stdFrameVec (K : Type*) [Ring K] (n : ℕ) : Fin (n + 2) → (Fin (n + 1) → K) :=
  Fin.lastCases (-1) (fun k ↦ Pi.single k 1)

/-- Explicit unfolding of `stdFrameVec` via `Fin.lastCases`. -/
theorem stdFrameVec_def (K : Type*) [Ring K] (n : ℕ) :
    stdFrameVec K n = Fin.lastCases (-1) (fun k ↦ Pi.single k 1) := rfl

/-- At `k.castSucc`, `stdFrameVec K n` is the `k`-th standard basis vector `Pi.single k 1`. -/
@[simp, grind =] theorem stdFrameVec_castSucc (K : Type*) [Ring K] (n : ℕ) (k : Fin (n + 1)) :
    stdFrameVec K n k.castSucc = Pi.single k 1 := Fin.lastCases_castSucc k

/-- At `Fin.last (n + 1)`, `stdFrameVec K n` is the constant vector `-1`. -/
@[simp, grind =] theorem stdFrameVec_last (K : Type*) [Ring K] (n : ℕ) :
    stdFrameVec K n (Fin.last (n + 1)) = -1 := Fin.lastCases_last

/-- Every vector in `stdFrameVec K n` over a nontrivial ring $K$ is nonzero. -/
theorem stdFrameVec_ne_zero (K : Type*) [Ring K] [Nontrivial K] (n : ℕ) (i : Fin (n + 2)) :
    stdFrameVec K n i ≠ 0 := by
  induction i using Fin.lastCases with
  | last => rw [stdFrameVec_last]; exact fun h ↦ one_ne_zero (neg_eq_zero.mp (congrFun h 0))
  | cast k => rw [stdFrameVec_castSucc]; simp

/-- Standard projective frame of $\mathbb{P}_K(K^{n+1})$ on `Fin (n + 2)`. -/
def stdProjectiveFrame (K : Type*) [Field K] (n : ℕ) :
    Fin (n + 2) → ℙ K (Fin (n + 1) → K) :=
  fun i ↦ mk K (stdFrameVec K n i) (stdFrameVec_ne_zero K n i)

/-- Explicit unfolding of `stdProjectiveFrame`. -/
theorem stdProjectiveFrame_def (K : Type*) [Field K] (n : ℕ) (i : Fin (n + 2)) :
    stdProjectiveFrame K n i = mk K (stdFrameVec K n i) (stdFrameVec_ne_zero K n i) := rfl

/-- At `k.castSucc`, `stdProjectiveFrame K n` is the coordinate point `[Pi.single k 1]`. -/
@[simp, grind =]
theorem stdProjectiveFrame_castSucc (K : Type*) [Field K] (n : ℕ) (k : Fin (n + 1)) :
    stdProjectiveFrame K n k.castSucc = mk K (Pi.single k 1) (fun h ↦ one_ne_zero
      ((Pi.single_eq_same (M := fun _ : Fin (n + 1) ↦ K) k (1 : K)).symm.trans (congrFun h k))) :=
  (mk_eq_mk_iff K _ _ _ _).mpr ⟨1, by simp⟩

/-- At `Fin.last (n + 1)`, `stdProjectiveFrame K n` is the all-ones unit point `[1]`. -/
@[simp, grind =] theorem stdProjectiveFrame_last (K : Type*) [Field K] (n : ℕ) :
    stdProjectiveFrame K n (Fin.last (n + 1)) = mk K 1 (fun h ↦ one_ne_zero (congrFun h 0)) :=
  (mk_eq_mk_iff K _ _ _ _).mpr ⟨-1, funext fun _ ↦ by simp⟩

end StandardFrame

section ProjectiveFrame

variable {K V W ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Fintype ι] [Fintype κ]

/-- A vector family $v : \iota \to V$ is a frame lift of $f : \iota \to \mathbb{P}_K(V)$ if every
$v_i$ is a nonzero representative of $f(i)$, the vectors $\{v_i \mid i \in \iota\}$ span $V$, and
$\sum_i c_i v_i = 0$ holds if and only if $c$ is constant. -/
def IsFrameLift (f : ι → ℙ K V) (v : ι → V) : Prop :=
  (∃ hv : ∀ i, v i ≠ 0, ∀ i, mk K (v i) (hv i) = f i) ∧
    Submodule.span K (Set.range v) = ⊤ ∧
    ∀ c : ι → K, ∑ i, c i • v i = 0 ↔ ∃ a : K, ∀ i, c i = a

/-- Explicit unfolding of `IsFrameLift`. -/
theorem isFrameLift_def (f : ι → ℙ K V) (v : ι → V) :
    IsFrameLift f v = ((∃ hv : ∀ i, v i ≠ 0, ∀ i, mk K (v i) (hv i) = f i) ∧
      Submodule.span K (Set.range v) = ⊤ ∧
      ∀ c : ι → K, ∑ i, c i • v i = 0 ↔ ∃ a : K, ∀ i, c i = a) := rfl

/-- Characterization of `IsFrameLift` by representative lifting, spanning, and constant-coefficient
linear relations. -/
@[grind =] theorem isFrameLift_iff {f : ι → ℙ K V} {v : ι → V} :
    IsFrameLift f v ↔ (∃ hv : ∀ i, v i ≠ 0, ∀ i, mk K (v i) (hv i) = f i) ∧
      Submodule.span K (Set.range v) = ⊤ ∧
      ∀ c : ι → K, ∑ i, c i • v i = 0 ↔ ∃ a : K, ∀ i, c i = a := Iff.rfl

/-- Every vector in a frame lift is nonzero. -/
theorem IsFrameLift.ne_zero {f : ι → ℙ K V} {v : ι → V} (hv : IsFrameLift f v) (i : ι) :
    v i ≠ 0 := hv.1.choose i

/-- Every vector in a frame lift projects to the corresponding point of $f$. -/
theorem IsFrameLift.mk_eq {f : ι → ℙ K V} {v : ι → V} (hv : IsFrameLift f v) (i : ι)
    (hvi : v i ≠ 0 := hv.ne_zero i) : mk K (v i) hvi = f i := hv.1.choose_spec i

/-- The vectors of a frame lift span $V$. -/
theorem IsFrameLift.span_eq_top {f : ι → ℙ K V} {v : ι → V} (hv : IsFrameLift f v) :
    Submodule.span K (Set.range v) = ⊤ := hv.2.1

/-- Linear combinations of a frame lift vanish iff all coefficients are equal. -/
theorem IsFrameLift.sum_smul_eq_zero_iff {f : ι → ℙ K V} {v : ι → V} (hv : IsFrameLift f v)
    (c : ι → K) : ∑ i, c i • v i = 0 ↔ ∃ a : K, ∀ i, c i = a := hv.2.2 c

/-- The sum of all vectors in a frame lift vanishes: $\sum_{i \in \iota} v_i = 0$. -/
theorem IsFrameLift.sum_eq_zero {f : ι → ℙ K V} {v : ι → V} (hv : IsFrameLift f v) :
    ∑ i, v i = 0 := by simpa using (hv.sum_smul_eq_zero_iff (fun _ ↦ 1)).mpr ⟨1, fun _ ↦ rfl⟩

/-- Rescaling a frame lift by any unit $u \in K^\times$ produces another frame lift of $f$. -/
theorem IsFrameLift.units_smul {f : ι → ℙ K V} {v : ι → V} (hv : IsFrameLift f v) (u : Kˣ) :
    IsFrameLift f (u • v) := by
  refine ⟨⟨fun i ↦ smul_ne_zero u.ne_zero (hv.ne_zero i), fun i ↦ ?_⟩, ?_, ?_⟩
  · rw [← hv.mk_eq i, mk_eq_mk_iff]; exact ⟨u, rfl⟩
  · rw [eq_top_iff, ← hv.span_eq_top, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hsmul := Submodule.smul_mem (Submodule.span K (Set.range (u • v)))
      ((u⁻¹ : Kˣ) : K) (Submodule.subset_span ⟨i, rfl⟩)
    simpa [Pi.smul_apply, Units.smul_def, inv_smul_smul₀ u.ne_zero] using hsmul
  · intro c
    have hsum : (∑ i, c i • (u • v) i) = (u : K) • ∑ i, c i • v i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, Units.smul_def, smul_comm]
    rw [hsum, smul_eq_zero_iff_right u.ne_zero, hv.sum_smul_eq_zero_iff]

/-- Transport of `IsFrameLift` along a $K$-linear isomorphism $e : V \simeq_K W$. -/
theorem IsFrameLift.mapEquiv {f : ι → ℙ K V} {v : ι → V}
    (hv : IsFrameLift f v) (e : V ≃ₗ[K] W) :
    IsFrameLift (Projectivization.mapEquiv e ∘ f) (e ∘ v) := by
  refine ⟨⟨fun i ↦ map_zero e ▸ e.injective.ne (hv.ne_zero i), fun i ↦ ?_⟩, ?_, ?_⟩
  · change mk K (e (v i)) _ = Projectivization.mapEquiv e (f i)
    rw [← hv.mk_eq i, mapEquiv_mk]
  · change Submodule.span K (Set.range (e.toLinearMap ∘ v)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, hv.span_eq_top, Submodule.map_top, LinearEquiv.range]
  · intro c
    have hsum : (∑ i, c i • (e ∘ v) i) = e (∑ i, c i • v i) := by
      simp [Function.comp_apply, map_sum, map_smul]
    rw [hsum, map_eq_zero_iff e e.injective]; exact hv.sum_smul_eq_zero_iff c

/-- Transport of `IsFrameLift` along an equivalence $\kappa \simeq \iota$ of finite index types. -/
theorem IsFrameLift.comp_equiv {f : ι → ℙ K V} {v : ι → V}
    (hv : IsFrameLift f v) (e : κ ≃ ι) : IsFrameLift (f ∘ e) (v ∘ e) := by
  refine ⟨⟨fun k ↦ hv.ne_zero (e k), fun k ↦ hv.mk_eq (e k)⟩, ?_, ?_⟩
  · rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hv.span_eq_top]
  · intro c
    have hsum : (∑ k, c k • v (e k)) = ∑ i, c (e.symm i) • v i := by
      calc (∑ k, c k • v (e k))
        _ = ∑ k, c (e.symm (e k)) • v (e k) := by simp
        _ = ∑ i, c (e.symm i) • v i := e.sum_comp fun i ↦ c (e.symm i) • v i
    change (∑ k, c k • v (e k)) = 0 ↔ _
    rw [hsum, hv.sum_smul_eq_zero_iff]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, fun k ↦ by simpa using ha (e k)⟩,
      fun ⟨a, ha⟩ ↦ ⟨a, fun i ↦ ha (e.symm i)⟩⟩

/-- $f : \iota \to \mathbb{P}_K(V)$ is a projective frame if $|\iota| \ge 2$ and it has a lift. -/
def IsProjectiveFrame (f : ι → ℙ K V) : Prop :=
  2 ≤ Fintype.card ι ∧ ∃ v : ι → V, IsFrameLift f v

/-- Explicit unfolding of `IsProjectiveFrame`. -/
theorem isProjectiveFrame_def (f : ι → ℙ K V) :
    IsProjectiveFrame f = (2 ≤ Fintype.card ι ∧ ∃ v : ι → V, IsFrameLift f v) := rfl

/-- Characterization of `IsProjectiveFrame` by index cardinality at least `2` and existence of a
frame lift. -/
@[grind =] theorem isProjectiveFrame_iff {f : ι → ℙ K V} :
    IsProjectiveFrame f ↔ 2 ≤ Fintype.card ι ∧ ∃ v : ι → V, IsFrameLift f v := Iff.rfl

/-- Transport of `IsProjectiveFrame` along a $K$-linear isomorphism $e : V \simeq_K W$. -/
theorem IsProjectiveFrame.mapEquiv {f : ι → ℙ K V}
    (hf : IsProjectiveFrame f) (e : V ≃ₗ[K] W) :
    IsProjectiveFrame (Projectivization.mapEquiv e ∘ f) :=
  let ⟨hcard, v, hv⟩ := hf; ⟨hcard, e ∘ v, hv.mapEquiv e⟩

/-- Post-composition with `mapEquiv e` preserves and reflects `IsProjectiveFrame`. -/
@[simp] theorem isProjectiveFrame_mapEquiv_comp_iff (e : V ≃ₗ[K] W) {f : ι → ℙ K V} :
    IsProjectiveFrame (mapEquiv e ∘ f) ↔ IsProjectiveFrame f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapEquiv e⟩
  convert h.mapEquiv e.symm using 1; ext i; exact ((mapEquiv e).symm_apply_apply (f i)).symm

/-- Transport of `IsProjectiveFrame` along an equivalence $\kappa \simeq \iota$ of index types. -/
theorem IsProjectiveFrame.comp_equiv {f : ι → ℙ K V}
    (hf : IsProjectiveFrame f) (e : κ ≃ ι) : IsProjectiveFrame (f ∘ e) :=
  let ⟨hcard, v, hv⟩ := hf; ⟨Fintype.card_congr e ▸ hcard, v ∘ e, hv.comp_equiv e⟩

/-- Reindexing along an equivalence $\kappa \simeq \iota$ preserves and reflects
`IsProjectiveFrame`. -/
@[simp] theorem isProjectiveFrame_comp_equiv_iff (e : κ ≃ ι) {f : ι → ℙ K V} :
    IsProjectiveFrame (f ∘ e) ↔ IsProjectiveFrame f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_equiv e⟩
  convert h.comp_equiv e.symm using 1; ext i; simp

private lemma projGenLinGroup_mk_smul_eq_mapEquiv (h : LinearMap.GeneralLinearGroup K V)
    (p : ℙ K V) : LinearMap.ProjGenLinGroup.mk K V h • p = mapEquiv h.toLinearEquiv p := by
  rw [projGenLinGroup_mk_smul, generalLinearGroup_smul_def, mapEquiv_apply]

/-- Action of `LinearMap.ProjGenLinGroup K V` preserves `IsProjectiveFrame`. -/
theorem IsProjectiveFrame.projGenLinGroup_smul {f : ι → ℙ K V}
    (hf : IsProjectiveFrame f) (g : LinearMap.ProjGenLinGroup K V) :
    IsProjectiveFrame (fun i ↦ g • f i) := by
  induction g using LinearMap.ProjGenLinGroup.induction_on with | hmk e =>
  convert hf.mapEquiv e.toLinearEquiv using 1
  ext i; exact projGenLinGroup_mk_smul_eq_mapEquiv e (f i)

/-! ### Deleted Bases, Dimension, General Position, and Basis-to-Frame Construction -/

/-- Deleting any index $i_0 \in \iota$ from a frame lift yields a linearly independent family. -/
theorem IsFrameLift.linearIndependent_deleted {f : ι → ℙ K V} {v : ι → V}
    (hv : IsFrameLift f v) (i₀ : ι) :
    LinearIndependent K (fun j : {j : ι // j ≠ i₀} ↦ v j.val) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro g hg j
  let c : ι → K := fun i ↦ if hi : i ≠ i₀ then g ⟨i, hi⟩ else 0
  have hc : ∑ i, c i • v i = 0 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun i ↦ c i • v i) i₀]
    have hc0 : c i₀ = 0 := by simp [c]
    have hsub : (∑ k : {k : ι // k ≠ i₀}, c k.val • v k.val) =
        ∑ k : {k : ι // k ≠ i₀}, g k • v k.val :=
      Finset.sum_congr rfl fun k _ ↦ by rw [show c k.val = g k from dite_eq_left k.property]
    rw [hc0, zero_smul, zero_add, hsub, hg]
  obtain ⟨a, ha⟩ := (hv.sum_smul_eq_zero_iff c).mp hc
  have ha0 : a = 0 := by simpa [c] using (ha i₀).symm
  have hj : c j.val = a := ha j.val
  rwa [show c j.val = g j from dite_eq_left j.property, ha0] at hj

/-- Deleting any index $i_0 \in \iota$ from a frame lift preserves the full $K$-span of $V$. -/
theorem IsFrameLift.span_deleted_eq_top {f : ι → ℙ K V} {v : ι → V}
    (hv : IsFrameLift f v) (i₀ : ι) :
    Submodule.span K (Set.range fun j : {j : ι // j ≠ i₀} ↦ v j.val) = ⊤ := by
  classical
  rw [eq_top_iff, ← hv.span_eq_top, Submodule.span_le]; rintro _ ⟨i, rfl⟩
  by_cases hi : i = i₀
  · subst hi; have hsum := hv.sum_eq_zero
    rw [Fintype.sum_eq_add_sum_subtype_ne v i] at hsum
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact neg_mem (sum_mem fun j _ ↦ Submodule.subset_span ⟨j, rfl⟩)
  · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

/-- The $K$-basis of $V$ formed by deleting a single index $i_0 \in \iota$ from a frame lift $v$. -/
noncomputable def IsFrameLift.deletedBasis {f : ι → ℙ K V} {v : ι → V}
    (hv : IsFrameLift f v) (i₀ : ι) : Module.Basis {j : ι // j ≠ i₀} K V :=
  Module.Basis.mk (hv.linearIndependent_deleted i₀) (hv.span_deleted_eq_top i₀).ge

/-- Evaluation of the deleted basis `hv.deletedBasis i₀` returns `v j.1`. -/
@[simp, grind =] theorem IsFrameLift.deletedBasis_apply {f : ι → ℙ K V} {v : ι → V}
    (hv : IsFrameLift f v) (i₀ : ι) (j : {j : ι // j ≠ i₀}) :
    hv.deletedBasis i₀ j = v j.val :=
  Module.Basis.mk_apply (hv.linearIndependent_deleted i₀) (hv.span_deleted_eq_top i₀).ge j

/-- If $\mathbb{P}_K(V)$ admits a projective frame on $\iota$, then $V$ is finite-dimensional. -/
theorem IsProjectiveFrame.finiteDimensional {f : ι → ℙ K V} (hf : IsProjectiveFrame f) :
    FiniteDimensional K V := by
  rcases hf with ⟨hcard, v, hv⟩
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  classical exact Module.Finite.of_basis (hv.deletedBasis i₀)

/-- If $f : \iota \to \mathbb{P}_K(V)$ is a projective frame, then $\dim_K(V) + 1 = |\iota|$. -/
theorem IsProjectiveFrame.finrank_add_one_eq_card {f : ι → ℙ K V} (hf : IsProjectiveFrame f) :
    Module.finrank K V + 1 = Fintype.card ι := by
  rcases hf with ⟨hcard, v, hv⟩
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  classical
  rw [Module.finrank_eq_card_basis (hv.deletedBasis i₀), Fintype.card_subtype_compl]
  have h1 : Fintype.card {x : ι // x = i₀} = 1 := Fintype.card_unique
  omega

/-- Deleting any index $i_0 \in \iota$ from a projective frame yields an independent subfamily. -/
theorem IsProjectiveFrame.independent_deleted {f : ι → ℙ K V}
    (hf : IsProjectiveFrame f) (i₀ : ι) : Independent (fun j : {j : ι // j ≠ i₀} ↦ f j.val) := by
  rcases hf with ⟨_, v, hv⟩
  convert Independent.mk (fun j : {j : ι // j ≠ i₀} ↦ v j.val)
    (fun j ↦ hv.ne_zero j.val) (hv.linearIndependent_deleted i₀) using 1
  ext j; exact (hv.mk_eq j.val).symm

/-- Every projective frame on a finite type $\iota$ is in $(|\iota| - 1)$-general position. -/
theorem IsProjectiveFrame.inGeneralPosition {f : ι → ℙ K V} (hf : IsProjectiveFrame f) :
    InGeneralPosition (Fintype.card ι - 1) f := by
  classical
  intro s hs
  have hlt : s.card < Fintype.card ι := by have := hf.1; omega
  have hsub : s ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ s, fun h ↦ by simp [h] at hlt⟩
  obtain ⟨i₀, _, hi₀s⟩ := Finset.exists_of_ssubset hsub
  exact (hf.independent_deleted i₀).comp_injective
    (h := fun x : s ↦ ⟨x.val, fun h ↦ hi₀s (h ▸ x.property)⟩)
    (fun x y hxy ↦ Subtype.ext (congrArg (fun z : {j : ι // j ≠ i₀} ↦ z.val) hxy))

/-- Every projective frame on $\mathbb{P}_K(V)$ is in $(\dim_K V)$-general position. -/
theorem IsProjectiveFrame.inGeneralPosition_finrank {f : ι → ℙ K V} (hf : IsProjectiveFrame f) :
    InGeneralPosition (Module.finrank K V) f := by
  have hdim : Module.finrank K V = Fintype.card ι - 1 := by
    have := hf.finrank_add_one_eq_card; omega
  exact hdim ▸ hf.inGeneralPosition

/-- Every projective frame with $3 \le |\iota|$ is injective (in $2$-general position). -/
theorem IsProjectiveFrame.injective_of_three_le_card {f : ι → ℙ K V}
    (hf : IsProjectiveFrame f) (hcard : 3 ≤ Fintype.card ι) : Function.Injective f :=
  inGeneralPosition_two_iff_injective.mp (hf.inGeneralPosition.mono (by omega))

/-- Extension of a deleted $K$-basis $b$ on $\{j \ne i_0\}$ by $-\sum_{j \ne i_0} b_j$. -/
noncomputable def frameVecOfDeletedBasis (i₀ : ι)
    (b : Module.Basis {j : ι // j ≠ i₀} K V) (i : ι) : V := by
  classical exact if hi : i ≠ i₀ then b ⟨i, hi⟩ else -∑ j : {j : ι // j ≠ i₀}, b j

/-- At any index `i ≠ i₀`, `frameVecOfDeletedBasis i₀ b i` agrees with `b ⟨i, hi⟩`. -/
@[simp, grind =] theorem frameVecOfDeletedBasis_apply_of_ne {i₀ : ι}
    (b : Module.Basis {j : ι // j ≠ i₀} K V) {i : ι} (hi : i ≠ i₀) :
    frameVecOfDeletedBasis i₀ b i = b ⟨i, hi⟩ := by
  classical simp [frameVecOfDeletedBasis, dite_eq_left hi]

/-- Every vector in `frameVecOfDeletedBasis i₀ b` is nonzero when $|\iota| \ge 2$. -/
theorem frameVecOfDeletedBasis_ne_zero (hcard : 2 ≤ Fintype.card ι)
    (i₀ : ι) (b : Module.Basis {j : ι // j ≠ i₀} K V) (i : ι) :
    frameVecOfDeletedBasis i₀ b i ≠ 0 := by
  classical
  by_cases hi : i ≠ i₀
  · simp [frameVecOfDeletedBasis, dite_eq_left hi, b.ne_zero]
  · push Not at hi; subst hi
    simp only [frameVecOfDeletedBasis, ne_eq, not_true_eq_false, ↓reduceDIte, neg_eq_zero]
    have hpos : 0 < Fintype.card {j : ι // j ≠ i} := by
      rw [Fintype.card_subtype_compl]
      have h1 : Fintype.card {x : ι // x = i} = 1 := Fintype.card_unique
      omega
    obtain ⟨j₁⟩ := Fintype.card_pos_iff.mp hpos
    exact fun hsum ↦ one_ne_zero <|
      Fintype.linearIndependent_iff.mp b.linearIndependent (fun _ ↦ (1 : K))
        (by simpa using hsum) j₁

/-- `frameVecOfDeletedBasis i₀ b` is a frame lift of its projective family ($2 \le |\iota|$). -/
theorem isFrameLift_frameVecOfDeletedBasis (hcard : 2 ≤ Fintype.card ι)
    (i₀ : ι) (b : Module.Basis {j : ι // j ≠ i₀} K V) :
    IsFrameLift
      (fun i ↦ mk K (frameVecOfDeletedBasis i₀ b i)
        (frameVecOfDeletedBasis_ne_zero hcard i₀ b i))
      (frameVecOfDeletedBasis i₀ b) := by
  classical
  refine ⟨⟨fun i ↦ frameVecOfDeletedBasis_ne_zero hcard i₀ b i, fun _ ↦ rfl⟩, ?_, ?_⟩
  · rw [eq_top_iff, ← b.span_eq, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨j.val, by simp [j.property]⟩
  · intro c
    have hrew : ∑ i, c i • frameVecOfDeletedBasis i₀ b i =
        ∑ j : {j : ι // j ≠ i₀}, (c j.val - c i₀) • b j := by
      rw [Fintype.sum_eq_add_sum_subtype_ne (fun i ↦ c i • frameVecOfDeletedBasis i₀ b i) i₀]
      have h0 : frameVecOfDeletedBasis i₀ b i₀ = -∑ j : {j : ι // j ≠ i₀}, b j := by
        simp [frameVecOfDeletedBasis]
      have h1 : (∑ j : {j : ι // j ≠ i₀}, c j.val • frameVecOfDeletedBasis i₀ b j.val) =
          ∑ j : {j : ι // j ≠ i₀}, c j.val • b j :=
        Finset.sum_congr rfl fun j _ ↦ by simp [j.property]
      rw [h0, h1, smul_neg, Finset.smul_sum, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (sub_smul (c j.val) (c i₀) (b j)).symm
    rw [hrew]
    refine ⟨fun h0 ↦ ?_, fun ⟨a, ha⟩ ↦ by simp [ha]⟩
    have hj := Fintype.linearIndependent_iff.mp b.linearIndependent (fun j ↦ c j.val - c i₀) h0
    refine ⟨c i₀, fun i ↦ ?_⟩
    by_cases hi : i = i₀
    · subst hi; rfl
    · exact sub_eq_zero.mp (hj ⟨i, hi⟩)

/-- Converse basis-to-frame construction: a $K$-basis on $\{j \ne i_0\}$ ($2 \le |\iota|$) extends
via $-\sum_{j \ne i_0} b(j)$ at $i_0$ to a projective frame on $\iota$. -/
theorem isProjectiveFrame_of_deletedBasis (hcard : 2 ≤ Fintype.card ι)
    (i₀ : ι) (b : Module.Basis {j : ι // j ≠ i₀} K V) :
    IsProjectiveFrame
      (fun i ↦ mk K (frameVecOfDeletedBasis i₀ b i)
        (frameVecOfDeletedBasis_ne_zero hcard i₀ b i)) :=
  ⟨hcard, frameVecOfDeletedBasis i₀ b, isFrameLift_frameVecOfDeletedBasis hcard i₀ b⟩

variable (K) in
/-- The vector family `stdFrameVec K n` is a frame lift of `stdProjectiveFrame K n`. -/
theorem isFrameLift_stdFrameVec (n : ℕ) :
    IsFrameLift (stdProjectiveFrame K n) (stdFrameVec K n) := by
  let e : Fin (n + 1) ≃ {j : Fin (n + 2) // j ≠ Fin.last (n + 1)} :=
    ⟨fun k ↦ ⟨k.castSucc, Fin.castSucc_ne_last k⟩, fun j ↦ j.val.castPred j.property,
      fun _ ↦ Fin.castPred_castSucc, fun j ↦ Subtype.ext (Fin.castSucc_castPred j.val j.property)⟩
  let b : Module.Basis {j : Fin (n + 2) // j ≠ Fin.last (n + 1)} K (Fin (n + 1) → K) :=
    (Pi.basisFun K (Fin (n + 1))).reindex e
  have heq : frameVecOfDeletedBasis (Fin.last (n + 1)) b = stdFrameVec K n := by
    ext i m
    induction i using Fin.lastCases with
    | last =>
      have h0 : frameVecOfDeletedBasis (Fin.last (n + 1)) b (Fin.last (n + 1)) =
          -∑ j : {j : Fin (n + 2) // j ≠ Fin.last (n + 1)}, b j := by
        dsimp only [frameVecOfDeletedBasis]
        simp only [ne_eq, not_true_eq_false, ↓reduceDIte, neg_inj]
        exact Finset.sum_congr (by ext; simp) (fun _ _ ↦ rfl)
      rw [h0, stdFrameVec_last]
      simp only [Pi.neg_apply, Pi.one_apply, Finset.sum_apply, neg_inj, ← e.sum_comp]
      simp [b, e, Pi.single_apply]
    | cast k =>
      have hk : k.castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last k
      rw [frameVecOfDeletedBasis_apply_of_ne b hk, stdFrameVec_castSucc]
      have hbe : b ⟨k.castSucc, hk⟩ = Pi.basisFun K (Fin (n + 1)) k := by
        change (Pi.basisFun K (Fin (n + 1))).reindex e (e k) = _; simp
      rw [hbe, Pi.basisFun_apply]
  have hlift := isFrameLift_frameVecOfDeletedBasis (by simp) (Fin.last (n + 1)) b
  exact ⟨⟨stdFrameVec_ne_zero K n, fun _ ↦ rfl⟩, by simpa only [heq] using hlift.span_eq_top,
    fun c ↦ by simpa only [heq] using hlift.sum_smul_eq_zero_iff c⟩

variable (K) in
/-- For every field $K$ and $n \in \mathbb{N}$, `stdProjectiveFrame K n` is a projective frame. -/
theorem isProjectiveFrame_stdProjectiveFrame (n : ℕ) :
    IsProjectiveFrame (stdProjectiveFrame K n) :=
  ⟨by simp, stdFrameVec K n, isFrameLift_stdFrameVec K n⟩

/-! ### Uniqueness of Frame Lifts and Regular Transitivity of $\mathrm{PGL}_K(V)$ -/

/-- **Up-to-Homothety Uniqueness of Frame Lifts**: any two frame lifts $v, w : \iota \to V$ of the
same projective frame ($|\iota| \ge 2$) differ by a unique global unit $u \in K^\times$. -/
theorem existsUnique_units_smul_of_isFrameLift {f : ι → ℙ K V} {v w : ι → V}
    (hcard : 2 ≤ Fintype.card ι) (hv : IsFrameLift f v) (hw : IsFrameLift f w) :
    ∃! u : Kˣ, w = u • v := by
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  have hex : ∀ i : ι, ∃ u : Kˣ, u • v i = w i := fun i ↦ by
    rw [← mk_eq_mk_iff K (w i) (v i) (hw.ne_zero i) (hv.ne_zero i), hw.mk_eq i, hv.mk_eq i]
  choose u hu using hex
  have hsum : ∑ i, (u i : K) • v i = 0 :=
    (Finset.sum_congr rfl fun i _ ↦ by rw [← Units.smul_def, hu i]).trans hw.sum_eq_zero
  obtain ⟨a, ha⟩ := (hv.sum_smul_eq_zero_iff (fun i ↦ (u i : K))).mp hsum
  have hau : ∀ i, u i = u i₀ := fun i ↦ Units.ext ((ha i).trans (ha i₀).symm)
  refine ⟨u i₀, funext fun i ↦ by simpa [Pi.smul_apply, hau i] using (hu i).symm, fun u' hu' ↦ ?_⟩
  have heq : (u' : K) • v i₀ = (u i₀ : K) • v i₀ := by
    have hi₀ : w i₀ = u' • v i₀ := congrFun hu' i₀
    rw [← Units.smul_def, ← hi₀, ← hu i₀, Units.smul_def]
  have hsub : ((u' : K) - (u i₀ : K)) • v i₀ = 0 := by rw [sub_smul, heq, sub_self]
  exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hv.ne_zero i₀)))

/-- Given any two projective frames $f : \iota \to \mathbb{P}_K(V)$ and $f' : \iota \to
\mathbb{P}_K(W)$ over the same finite index type $\iota$, there exists a $K$-linear isomorphism $e :
V \simeq_K W$ such that $\mathbb{P}(e) \circ f = f'$. -/
theorem exists_linearEquiv_comp_eq_of_isProjectiveFrame
    {f : ι → ℙ K V} {f' : ι → ℙ K W}
    (hf : IsProjectiveFrame f) (hf' : IsProjectiveFrame f') :
    ∃ e : V ≃ₗ[K] W, mapEquiv e ∘ f = f' := by
  rcases hf with ⟨hcard, v, hv⟩; rcases hf' with ⟨_, w, hw⟩
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  classical
  let bv := hv.deletedBasis i₀; let bw := hw.deletedBasis i₀
  let e : V ≃ₗ[K] W := bv.equiv bw (Equiv.refl _)
  have hev : ∀ i : ι, e (v i) = w i := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi
      have hvi := eq_neg_of_add_eq_zero_left
        (Fintype.sum_eq_add_sum_subtype_ne v i ▸ hv.sum_eq_zero)
      have hwi := eq_neg_of_add_eq_zero_left
        (Fintype.sum_eq_add_sum_subtype_ne w i ▸ hw.sum_eq_zero)
      rw [hvi, hwi, map_neg, map_sum]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hv.deletedBasis_apply i j, ← hw.deletedBasis_apply i j]
      exact bv.equiv_apply j bw (Equiv.refl _)
    · rw [← hv.deletedBasis_apply i₀ ⟨i, hi⟩, ← hw.deletedBasis_apply i₀ ⟨i, hi⟩]
      exact bv.equiv_apply ⟨i, hi⟩ bw (Equiv.refl _)
  refine ⟨e, funext fun i ↦ ?_⟩
  rw [Function.comp_apply, ← hv.mk_eq i, mapEquiv_mk, ← hw.mk_eq i, mk_eq_mk_iff]
  exact ⟨1, by simp [hev i]⟩

/-- **Scalar Rigidity on Projective Frames**: if $K$-linear isomorphisms $e_1, e_2 : V \simeq_K W$
induce the same map on a projective frame $f : \iota \to \mathbb{P}_K(V)$, then there exists a
unique unit $u \in K^\times$ such that $e_2(x) = u \cdot e_1(x)$ for all $x \in V$. -/
theorem existsUnique_units_smul_linearEquiv_of_isProjectiveFrame
    {f : ι → ℙ K V} (hf : IsProjectiveFrame f) {e₁ e₂ : V ≃ₗ[K] W}
    (he : mapEquiv e₁ ∘ f = mapEquiv e₂ ∘ f) :
    ∃! u : Kˣ, ∀ x : V, e₂ x = (u : K) • e₁ x := by
  rcases hf with ⟨hcard, v, hv⟩
  obtain ⟨u, hu, huniq⟩ := existsUnique_units_smul_of_isFrameLift hcard
    (hv.mapEquiv e₁) (he ▸ hv.mapEquiv e₂)
  refine ⟨u, ?_, fun u' hu' ↦ huniq u' (funext fun i ↦ ?_)⟩
  · have hlin : e₂.toLinearMap = (u : K) • e₁.toLinearMap :=
      LinearMap.ext_on_range hv.span_eq_top fun i ↦ by
        simpa [Function.comp_apply, Units.smul_def] using congrFun hu i
    exact fun x ↦ DFunLike.congr_fun hlin x
  · simpa [Function.comp_apply, Units.smul_def] using hu' (v i)

/-- **Regular Transitivity of $\mathrm{PGL}_K(V)$ on Projective Frames**: given any two projective
frames $f, f' : \iota \to \mathbb{P}_K(V)$ indexed by the same finite type $\iota$, there exists a
unique element $g \in \mathrm{PGL}_K(V)$ such that $g \cdot f(i) = f'(i)$ for all $i \in \iota$. -/
theorem existsUnique_projGenLinGroup_smul_eq_of_isProjectiveFrame
    {f f' : ι → ℙ K V} (hf : IsProjectiveFrame f) (hf' : IsProjectiveFrame f') :
    ∃! g : LinearMap.ProjGenLinGroup K V, ∀ i : ι, g • f i = f' i := by
  obtain ⟨e, he⟩ := exists_linearEquiv_comp_eq_of_isProjectiveFrame hf hf'
  let e₀ : LinearMap.GeneralLinearGroup K V := LinearMap.GeneralLinearGroup.ofLinearEquiv e
  let g₀ : LinearMap.ProjGenLinGroup K V := LinearMap.ProjGenLinGroup.mk K V e₀
  have hg₀ : ∀ i : ι, g₀ • f i = f' i := fun i ↦ by
    rw [projGenLinGroup_mk_smul_eq_mapEquiv]; exact congrFun he i
  refine ⟨g₀, hg₀, fun g hg ↦ ?_⟩
  induction g using LinearMap.ProjGenLinGroup.induction_on with | hmk e' =>
  have heq : mapEquiv e ∘ f = mapEquiv e'.toLinearEquiv ∘ f := funext fun i ↦ by
    change mapEquiv e (f i) = mapEquiv e'.toLinearEquiv (f i)
    rw [← projGenLinGroup_mk_smul_eq_mapEquiv e', hg i]; exact congrFun he i
  obtain ⟨u, hu, _⟩ := existsUnique_units_smul_linearEquiv_of_isProjectiveFrame hf heq
  refine LinearMap.ProjGenLinGroup.mk_eq_mk_iff_exists_scalar.mpr ⟨u, ?_⟩
  ext x; simpa [e₀] using hu x

/-- An element $g \in \mathrm{PGL}_K(V)$ fixes every point of a projective frame $f$ iff $g = 1$. -/
@[simp] theorem projGenLinGroup_smul_eq_self_iff_eq_one
    {f : ι → ℙ K V} (hf : IsProjectiveFrame f) {g : LinearMap.ProjGenLinGroup K V} :
    (∀ i : ι, g • f i = f i) ↔ g = 1 := by
  refine ⟨fun hg ↦ ?_, fun h ↦ h ▸ fun _ ↦ one_smul _ _⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_projGenLinGroup_smul_eq_of_isProjectiveFrame hf hf
  exact (huniq g hg).trans (huniq 1 (fun _ ↦ one_smul _ _)).symm

end ProjectiveFrame

/-! ### Concrete Non-Vacuity and Separation Witnesses over $\mathbb{Q}$ -/

section Witnesses

/-- Witness: `stdProjectiveFrame ℚ 1` is a frame on $\mathbb{P}_{\mathbb{Q}}(\mathbb{Q}^2)$. -/
theorem isProjectiveFrame_stdProjectiveFrame_rat_one :
    IsProjectiveFrame (stdProjectiveFrame ℚ 1) :=
  isProjectiveFrame_stdProjectiveFrame ℚ 1

/-- Vector representatives in $\mathbb{Q}^3$ of four distinct collinear points on $z = 0$. -/
def planarCollinearVec : Fin 4 → (Fin 3 → ℚ)
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![1, 1, 0]
  | 3 => ![1, 2, 0]

/-- Explicit unfolding of `planarCollinearVec`. -/
theorem planarCollinearVec_def :
    planarCollinearVec 0 = ![1, 0, 0] ∧ planarCollinearVec 1 = ![0, 1, 0] ∧
      planarCollinearVec 2 = ![1, 1, 0] ∧ planarCollinearVec 3 = ![1, 2, 0] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Each vector in `planarCollinearVec` is nonzero. -/
theorem planarCollinearVec_ne_zero (i : Fin 4) : planarCollinearVec i ≠ 0 := by
  fin_cases i <;> intro h <;> have h0 := congrFun h 0 <;> have h1 := congrFun h 1 <;>
    simp [planarCollinearVec] at h0 h1

/-- Explicit family of four distinct collinear points in $\mathbb{P}_{\mathbb{Q}}(\mathbb{Q}^3)$. -/
def planarCollinearFamily : Fin 4 → ℙ ℚ (Fin 3 → ℚ) :=
  fun i ↦ mk ℚ (planarCollinearVec i) (planarCollinearVec_ne_zero i)

/-- Explicit unfolding of `planarCollinearFamily`. -/
theorem planarCollinearFamily_def (i : Fin 4) :
    planarCollinearFamily i = mk ℚ (planarCollinearVec i) (planarCollinearVec_ne_zero i) := rfl

/-- The four points of `planarCollinearFamily` are pairwise distinct. -/
theorem planarCollinearFamily_injective : Function.Injective planarCollinearFamily := by
  intro i j hij
  rcases (mk_eq_mk_iff ℚ _ _ _ _).mp hij with ⟨u, hu⟩
  have h0 : (u : ℚ) * planarCollinearVec j 0 = planarCollinearVec i 0 := congrFun hu 0
  have h1 : (u : ℚ) * planarCollinearVec j 1 = planarCollinearVec i 1 := congrFun hu 1
  fin_cases i <;> fin_cases j <;>
    simp only [planarCollinearVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, mul_one] at h0 h1 ⊢ <;>
    linarith

/-- The range of `planarCollinearFamily` is collinear in $\mathbb{P}_{\mathbb{Q}}(\mathbb{Q}^3)$. -/
theorem isCollinear_range_planarCollinearFamily :
    IsCollinear (Set.range planarCollinearFamily) := by
  let W : Submodule ℚ (Fin 3 → ℚ) := Submodule.span ℚ {![1, 0, 0], ![0, 1, 0]}
  refine ⟨W.projectivization, (Subspace.submodule.apply_symm_apply W).symm ▸
    Module.Finite.span_of_finite ℚ (Set.toFinite ({![1, 0, 0], ![0, 1, 0]} : Set (Fin 3 → ℚ))),
    ?_, ?_⟩
  · rw [Subspace.submodule.apply_symm_apply]
    have hle : Module.finrank ℚ W ≤ ({![1, 0, 0], ![0, 1, 0]} : Finset (Fin 3 → ℚ)).card := by
      simpa [W] using finrank_span_le_card ({![1, 0, 0], ![0, 1, 0]} : Set (Fin 3 → ℚ))
    exact hle.trans Finset.card_le_two
  · rintro _ ⟨i, rfl⟩
    have he0 : (![1, 0, 0] : Fin 3 → ℚ) ∈ W := Submodule.subset_span (by simp)
    have he1 : (![0, 1, 0] : Fin 3 → ℚ) ∈ W := Submodule.subset_span (by simp)
    refine (Submodule.mk_mem_projectivization_iff W (planarCollinearVec_ne_zero i)).mpr ?_
    fin_cases i
    · exact he0
    · exact he1
    · change (![1, 1, 0] : Fin 3 → ℚ) ∈ W
      rw [show (![1, 1, 0] : Fin 3 → ℚ) = ![1, 0, 0] + ![0, 1, 0] by ext k; fin_cases k <;> simp]
      exact W.add_mem he0 he1
    · change (![1, 2, 0] : Fin 3 → ℚ) ∈ W
      rw [show (![1, 2, 0] : Fin 3 → ℚ) = ![1, 0, 0] + (2 : ℚ) • ![0, 1, 0] by
        ext k; fin_cases k <;> simp]
      exact W.add_mem he0 (W.smul_mem 2 he1)

/-- `planarCollinearFamily` has $2$-general position in $\mathbb{P}_{\mathbb{Q}}(\mathbb{Q}^3)$. -/
theorem inGeneralPosition_two_planarCollinearFamily :
    InGeneralPosition 2 planarCollinearFamily :=
  inGeneralPosition_two_iff_injective.mpr planarCollinearFamily_injective

/-- `planarCollinearFamily` is not in $3$-general position, because its first three points satisfy
$v_0 + v_1 - v_2 = 0$. -/
theorem not_inGeneralPosition_three_planarCollinearFamily :
    ¬ InGeneralPosition 3 planarCollinearFamily := by
  intro hgp
  let s : Finset (Fin 4) := {0, 1, 2}
  have hind := independent_iff.mp (hgp s (by decide))
  choose u hu using fun k : Fin 4 ↦
    exists_smul_eq_mk_rep ℚ (planarCollinearVec k) (planarCollinearVec_ne_zero k)
  let emb : Fin 3 → s := ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  have hemb : Function.Injective emb := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [emb] at hab ⊢
  have hli3 : LinearIndependent ℚ (fun j : Fin 3 ↦ (planarCollinearFamily j.castSucc).rep) := by
    convert hind.comp emb hemb using 1; ext j; fin_cases j <;> rfl
  have hli_vec : LinearIndependent ℚ (fun j : Fin 3 ↦ planarCollinearVec j.castSucc) := by
    convert hli3.units_smul (fun j : Fin 3 ↦ (u j.castSucc)⁻¹) using 1
    ext j m; simp [planarCollinearFamily, ← hu j.castSucc]
  have hdep : (1 : ℚ) • planarCollinearVec 0 + (1 : ℚ) • planarCollinearVec 1 +
      (-1 : ℚ) • planarCollinearVec 2 = 0 := by ext m; fin_cases m <;> simp [planarCollinearVec]
  have h0 := Fintype.linearIndependent_iff.mp hli_vec ![1, 1, -1]
    (by rw [Fin.sum_univ_three]; exact hdep) 0
  norm_num at h0

/-- `planarCollinearFamily` is not a projective frame of $\mathbb{P}_{\mathbb{Q}}(\mathbb{Q}^3)$,
separating $2$-general position from `IsProjectiveFrame`. -/
theorem not_isProjectiveFrame_planarCollinearFamily :
    ¬ IsProjectiveFrame planarCollinearFamily :=
  fun hf ↦ not_inGeneralPosition_three_planarCollinearFamily hf.inGeneralPosition

/-- Negative witness for `IsFrameLift` over $\mathbb{Q}$: no vector family `v : Fin 4 → Fin 3 → ℚ`
(in particular, `planarCollinearVec`) is a frame lift of `planarCollinearFamily`. -/
theorem not_isFrameLift_planarCollinearFamily (v : Fin 4 → (Fin 3 → ℚ)) :
    ¬ IsFrameLift planarCollinearFamily v :=
  fun hv ↦ not_isProjectiveFrame_planarCollinearFamily ⟨by decide, v, hv⟩

end Witnesses

end Projectivization
