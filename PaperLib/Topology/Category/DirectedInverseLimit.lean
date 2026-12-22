module

public import Mathlib.Topology.Homeomorph.Lemmas

import TauCeti.Topology.Compactness.InverseSystem

/-!
# Directed Inverse Limits of Topological Spaces

This module develops concrete topological inverse limits
$\varprojlim_{\gamma \in \Gamma} P_\gamma$ of inverse systems
$(P_\gamma, f_{\gamma_1 \le \gamma_2})$ indexed by arbitrary preorders and directed preorders
$\Gamma$, extending the sequential $\mathbb{N}$-indexed theory in
`PaperLib.Topology.Category.InverseLimit`.

## Main declarations

* `Topology.DirectedInverseLimitSet` and `Topology.DirectedInverseLimit`: the coherent thread
  subset of $\prod_{\gamma \in \Gamma} P_\gamma$ and its subtype carrier with inherited subspace
  topology and Hausdorff separation (`Topology.DirectedInverseLimit.instTopologicalSpace`,
  `Topology.DirectedInverseLimit.instT2Space`).
* `Topology.DirectedInverseLimit.bond`, `Topology.DirectedInverseLimit.proj`,
  `Topology.DirectedInverseLimit.isInducing_val`, `Topology.DirectedInverseLimit.isEmbedding_val`,
  and `Topology.DirectedInverseLimit.continuous_proj`: coherence, coordinate projections, and
  embedding into the product space.
* `Topology.isClosed_directedInverseLimitSet`, `Topology.compactSpace_directedInverseLimit`, and
  `Topology.nonempty_directedInverseLimit`: closedness in the product, Tychonoff compactness, and
  nonemptiness for continuous inverse systems of compact Hausdorff spaces.
* `Topology.DirectedInverseLimit.restrict`, `Topology.DirectedInverseLimit.cofinalExtend`,
  `Topology.DirectedInverseLimit.cofinalEquiv`, and
  `Topology.DirectedInverseLimit.cofinalHomeomorph`: cofinal restriction homeomorphism for
  arbitrary topological inverse systems over directed preorders.
* `Topology.DirectedInverseLimit.lift`, `Topology.DirectedInverseLimit.lift_unique`,
  `Topology.DirectedInverseLimit.existsUnique_lift`,
  `Topology.DirectedInverseLimit.continuous_lift_iff`,
  `Topology.DirectedInverseLimit.continuous_lift`,
  `Topology.DirectedInverseLimit.surjective_lift`, and
  `Topology.DirectedInverseLimit.liftHomeomorph`: universal cone lifts from a space $Z$,
  surjectivity from a compact space via the finite intersection property, and induced
  homeomorphisms.
* `Topology.quotientKerHomeomorphOfSurjective` and
  `Topology.DirectedInverseLimit.quotientKerHomeomorph`: compact-to-Hausdorff fibre-quotient
  homeomorphisms `Quotient (Setoid.ker g) ≃ₜ Y` and their specialization to compatible lifts.
* `Topology.DirectedInverseLimit.equivConst`, `Topology.DirectedInverseLimit.homeomorphConst`,
  `Topology.DirectedInverseLimit.instNontrivialConst`, and concrete positive and sharpness
  witnesses on `Bool` and `ℕ`.

## References

* Patrik Lundström, *An infinite completely normal basis theorem*, arXiv:2610.22247 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Topology

section Core

variable {Γ : Type*} [Preorder Γ]

/-- The subset of $\prod_{\gamma \in \Gamma} P_\gamma$ consisting of all coherent threads
$x = (x_\gamma)_{\gamma \in \Gamma}$ satisfying $f_{\gamma_1 \le \gamma_2}(x_{\gamma_2}) =
x_{\gamma_1}$ for all $\gamma_1 \le \gamma_2$ in a preordered index type $\Gamma$. -/
def DirectedInverseLimitSet (P : Γ → Type*)
    (f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁) : Set (∀ γ, P γ) :=
  {x | ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), f h (x γ₂) = x γ₁}

/-- Definitional unfolding of `Topology.DirectedInverseLimitSet`. -/
lemma directedInverseLimitSet_def (P : Γ → Type*)
    (f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁) :
    DirectedInverseLimitSet P f =
      {x : ∀ γ, P γ | ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), f h (x γ₂) = x γ₁} := rfl

@[simp, grind =]
lemma mem_directedInverseLimitSet_iff {P : Γ → Type*}
    {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁} {x : ∀ γ, P γ} :
    x ∈ DirectedInverseLimitSet P f ↔ ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), f h (x γ₂) = x γ₁ :=
  Iff.rfl

/-- The inverse limit $\varprojlim_{\gamma \in \Gamma} P_\gamma$ of an inverse system
$(P_\gamma, f_{\gamma_1 \le \gamma_2})$ over a preordered index type $\Gamma$, realized as the
subtype `Topology.DirectedInverseLimitSet P f` of $\prod_{\gamma \in \Gamma} P_\gamma$. -/
def DirectedInverseLimit (P : Γ → Type*)
    (f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁) : Type _ :=
  DirectedInverseLimitSet P f

/-- Definitional unfolding of `Topology.DirectedInverseLimit`. -/
lemma directedInverseLimit_def (P : Γ → Type*)
    (f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁) :
    DirectedInverseLimit P f = DirectedInverseLimitSet P f := rfl

namespace DirectedInverseLimit

variable {P : Γ → Type*} {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}

/-- Coercion from `Topology.DirectedInverseLimit P f` to the product
$\prod_{\gamma \in \Gamma} P_\gamma$. -/
instance instCoeFun : CoeFun (DirectedInverseLimit P f) (fun _ ↦ ∀ γ : Γ, P γ) :=
  ⟨Subtype.val⟩

/-- Two coherent threads in `Topology.DirectedInverseLimit P f` are equal if and only if all of
their coordinates agree. -/
@[ext]
lemma ext {x y : DirectedInverseLimit P f} (h : ∀ γ : Γ, x.val γ = y.val γ) : x = y :=
  Subtype.ext (funext h)

/-- Coherence $f_{\gamma_1 \le \gamma_2}(x_{\gamma_2}) = x_{\gamma_1}$ of a thread in
`Topology.DirectedInverseLimit P f`. -/
lemma bond (x : DirectedInverseLimit P f) {γ₁ γ₂ : Γ} (h : γ₁ ≤ γ₂) :
    f h (x.val γ₂) = x.val γ₁ :=
  x.property h

/-- The $\gamma$-th coordinate projection $\pi_\gamma \colon \varprojlim P \to P_\gamma$. -/
def proj (γ : Γ) (x : DirectedInverseLimit P f) : P γ :=
  x.val γ

/-- Definitional unfolding of `Topology.DirectedInverseLimit.proj`. -/
lemma proj_def (γ : Γ) : proj (P := P) (f := f) γ = fun x ↦ x.val γ := rfl

@[simp, grind =]
lemma proj_apply (γ : Γ) (x : DirectedInverseLimit P f) : proj γ x = x.val γ := rfl

section Topology

variable [∀ γ, TopologicalSpace (P γ)]

/-- Subspace topology on `Topology.DirectedInverseLimit P f` inherited from the product topology on
$\prod_{\gamma \in \Gamma} P_\gamma$. -/
instance instTopologicalSpace : TopologicalSpace (DirectedInverseLimit P f) :=
  inferInstanceAs (TopologicalSpace (DirectedInverseLimitSet P f))

/-- The inverse limit of a family of Hausdorff spaces is Hausdorff. -/
instance instT2Space [∀ γ, T2Space (P γ)] : T2Space (DirectedInverseLimit P f) :=
  inferInstanceAs (T2Space (DirectedInverseLimitSet P f))

/-- The canonical inclusion `Subtype.val : DirectedInverseLimit P f → ∀ γ, P γ` is topologically
inducing. -/
lemma isInducing_val : IsInducing (Subtype.val : DirectedInverseLimit P f → ∀ γ, P γ) :=
  ⟨rfl⟩

/-- The canonical inclusion `Subtype.val : DirectedInverseLimit P f → ∀ γ, P γ` is a topological
embedding. -/
lemma isEmbedding_val : IsEmbedding (Subtype.val : DirectedInverseLimit P f → ∀ γ, P γ) :=
  ⟨isInducing_val, Subtype.val_injective⟩

/-- Every coordinate projection `DirectedInverseLimit.proj γ` is continuous. -/
@[fun_prop]
lemma continuous_proj (γ : Γ) : Continuous (proj (P := P) (f := f) γ) :=
  (continuous_apply γ).comp continuous_subtypeVal

end Topology

end DirectedInverseLimit

/-- In a continuous inverse system of Hausdorff spaces over a preorder, the coherent thread set
`Topology.DirectedInverseLimitSet P f` is closed in $\prod_{\gamma \in \Gamma} P_\gamma$. -/
theorem isClosed_directedInverseLimitSet {P : Γ → Type*}
    {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
    [∀ γ, TopologicalSpace (P γ)] [∀ γ, T2Space (P γ)]
    (hf : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h)) :
    IsClosed (DirectedInverseLimitSet P f) := by
  have hset : DirectedInverseLimitSet P f =
      ⋂ (γ₁ : Γ) (γ₂ : Γ) (h : γ₁ ≤ γ₂), {x : ∀ γ, P γ | f h (x γ₂) = x γ₁} := by
    ext x
    simp only [mem_directedInverseLimitSet_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hset]
  exact isClosed_iInter fun γ₁ ↦ isClosed_iInter fun γ₂ ↦ isClosed_iInter fun h ↦
    isClosed_eq ((hf h).comp (continuous_apply γ₂)) (continuous_apply γ₁)

/-- The inverse limit of a continuous inverse system of compact Hausdorff spaces over a preorder is
compact. -/
theorem compactSpace_directedInverseLimit {P : Γ → Type*}
    {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
    [∀ γ, TopologicalSpace (P γ)] [∀ γ, CompactSpace (P γ)] [∀ γ, T2Space (P γ)]
    (hf : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h)) :
    CompactSpace (DirectedInverseLimit P f) :=
  isCompact_iff_compactSpace.mp (isClosed_directedInverseLimitSet hf).isCompact

/-- The inverse limit of a continuous functorial inverse system of nonempty compact Hausdorff spaces
over a directed preorder is nonempty. -/
theorem nonempty_directedInverseLimit [IsDirected Γ (· ≤ ·)] {P : Γ → Type*}
    {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
    [∀ γ, TopologicalSpace (P γ)] [∀ γ, CompactSpace (P γ)] [∀ γ, T2Space (P γ)]
    [∀ γ, Nonempty (P γ)]
    (hf_id : ∀ (γ : Γ) (x : P γ), f le_rfl x = x)
    (hf_comp : ∀ ⦃γ₁ γ₂ γ₃ : Γ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (x : P γ₃),
      f (h₁₂.trans h₂₃) x = f h₁₂ (f h₂₃ x))
    (hf : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h)) :
    Nonempty (DirectedInverseLimit P f) := by
  have _ : InverseSystem f :=
    { map_self := fun _ x ↦ hf_id _ x
      map_map := fun _ _ _ h₁₂ h₂₃ x ↦ (hf_comp h₁₂ h₂₃ x).symm }
  obtain ⟨x, hx⟩ := TauCeti.exists_forall_map_eq_of_compact_t2 f hf
  exact ⟨⟨x, hx⟩⟩

end Core

namespace DirectedInverseLimit

section Cofinal

variable {Γ : Type*} [Preorder Γ] {P : Γ → Type*}
  {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}

/-- Restriction of a coherent thread in $\varprojlim_{\gamma \in \Gamma} P_\gamma$ to a subset
$\Gamma' \subseteq \Gamma$. -/
def restrict (Γ' : Set Γ) (x : DirectedInverseLimit P f) :
    DirectedInverseLimit (fun γ' : Γ' ↦ P γ'.val) (fun _ _ h ↦ f h) :=
  ⟨fun γ' ↦ x.val γ'.val, fun _ _ h ↦ x.property h⟩

/-- Definitional unfolding of `Topology.DirectedInverseLimit.restrict`. -/
lemma restrict_def (Γ' : Set Γ) :
    restrict (P := P) (f := f) Γ' = fun x ↦ ⟨fun γ' ↦ x.val γ'.val, fun _ _ h ↦ x.property h⟩ := rfl

@[simp, grind =]
lemma restrict_apply (Γ' : Set Γ) (x : DirectedInverseLimit P f) (γ' : Γ') :
    (restrict Γ' x).val γ' = x.val γ'.val := rfl

/-- Restricting coherent threads to a subset $\Gamma' \subseteq \Gamma$ is continuous. -/
@[fun_prop]
lemma continuous_restrict [∀ γ, TopologicalSpace (P γ)] (Γ' : Set Γ) :
    Continuous (restrict (P := P) (f := f) Γ') :=
  (continuous_pi fun γ' ↦ continuous_proj γ'.val).subtype_mk _

section CofinalExtend

variable [IsDirected Γ (· ≤ ·)] {Γ' : Set Γ}
  (h_cof : ∀ γ : Γ, ∃ γ' ∈ Γ', γ ≤ γ')
  (hf_comp : ∀ ⦃γ₁ γ₂ γ₃ : Γ⦄ (h₁₂ : γ₁ ≤ γ₂) (h₂₃ : γ₂ ≤ γ₃) (x : P γ₃),
    f (h₁₂.trans h₂₃) x = f h₁₂ (f h₂₃ x))

include h_cof hf_comp

/-- Independence of the bonding-map pullback `f h (y.1 γ')` from the choice of upper bound
`γ' ∈ Γ'` above `γ` in a directed preorder with a cofinal subset `Γ'`. -/
private lemma cofinalExtend_coord_eq
    (y : DirectedInverseLimit (fun γ' : Γ' ↦ P γ'.val) (fun _ _ h ↦ f h))
    {γ : Γ} {γ'₁ γ'₂ : Γ'} (h₁ : γ ≤ γ'₁.val) (h₂ : γ ≤ γ'₂.val) :
    f h₁ (y.val γ'₁) = f h₂ (y.val γ'₂) := by
  obtain ⟨γ₀, h₁₀, h₂₀⟩ := directed_of (· ≤ ·) γ'₁.val γ'₂.val
  obtain ⟨γ₃, hγ₃, h₀₃⟩ := h_cof γ₀
  have h₁₃ : γ'₁ ≤ ⟨γ₃, hγ₃⟩ := h₁₀.trans h₀₃
  have h₂₃ : γ'₂ ≤ ⟨γ₃, hγ₃⟩ := h₂₀.trans h₀₃
  calc
    f h₁ (y.val γ'₁) = f h₁ (f h₁₃ (y.val ⟨γ₃, hγ₃⟩)) := by rw [y.bond h₁₃]
    _ = f (h₁.trans h₁₃) (y.val ⟨γ₃, hγ₃⟩) := (hf_comp h₁ h₁₃ _).symm
    _ = f (h₂.trans h₂₃) (y.val ⟨γ₃, hγ₃⟩) := rfl
    _ = f h₂ (f h₂₃ (y.val ⟨γ₃, hγ₃⟩)) := hf_comp h₂ h₂₃ _
    _ = f h₂ (y.val γ'₂) := by rw [y.bond h₂₃]

/-- Extension of a coherent thread indexed by a cofinal subset $\Gamma' \subseteq \Gamma$ of a
directed preorder to a coherent thread over all of $\Gamma$, sending $y$ at index $\gamma$ to
$f_{\gamma \le \gamma'}(y_{\gamma'})$ for any $\gamma' \in \Gamma'$ with $\gamma \le \gamma'$. -/
noncomputable def cofinalExtend
    (y : DirectedInverseLimit (fun γ' : Γ' ↦ P γ'.val) (fun _ _ h ↦ f h)) :
    DirectedInverseLimit P f :=
  ⟨fun γ ↦ f (h_cof γ).choose_spec.2 (y.val ⟨(h_cof γ).choose, (h_cof γ).choose_spec.1⟩), by
    intro γ₁ γ₂ h₁₂
    rw [← hf_comp h₁₂ (h_cof γ₂).choose_spec.2]
    exact cofinalExtend_coord_eq h_cof hf_comp y (h₁₂.trans (h_cof γ₂).choose_spec.2)
      (h_cof γ₁).choose_spec.2⟩

/-- Definitional unfolding of `Topology.DirectedInverseLimit.cofinalExtend`. -/
lemma cofinalExtend_def
    (y : DirectedInverseLimit (fun γ' : Γ' ↦ P γ'.val) (fun _ _ h ↦ f h)) (γ : Γ) :
    (cofinalExtend h_cof hf_comp y).val γ =
      f (h_cof γ).choose_spec.2 (y.val ⟨(h_cof γ).choose, (h_cof γ).choose_spec.1⟩) := rfl

/-- Coordinate formula for `Topology.DirectedInverseLimit.cofinalExtend` using any cofinal upper
bound $\gamma' \in \Gamma'$ with $\gamma \le \gamma'$. -/
lemma cofinalExtend_apply_of_le
    (y : DirectedInverseLimit (fun γ' : Γ' ↦ P γ'.val) (fun _ _ h ↦ f h))
    {γ : Γ} {γ' : Γ'} (h : γ ≤ γ'.val) :
    (cofinalExtend h_cof hf_comp y).val γ = f h (y.val γ') :=
  cofinalExtend_coord_eq h_cof hf_comp y (h_cof γ).choose_spec.2 h

@[simp, grind =]
lemma cofinalExtend_apply_coe
    (y : DirectedInverseLimit (fun γ' : Γ' ↦ P γ'.val) (fun _ _ h ↦ f h)) (γ' : Γ') :
    (cofinalExtend h_cof hf_comp y).val γ'.val = y.val γ' := by
  rw [cofinalExtend_apply_of_le h_cof hf_comp y (le_rfl : γ'.val ≤ γ'.val)]
  exact y.bond (le_rfl : γ' ≤ γ')

@[simp, grind =]
lemma restrict_cofinalExtend
    (y : DirectedInverseLimit (fun γ' : Γ' ↦ P γ'.val) (fun _ _ h ↦ f h)) :
    restrict Γ' (cofinalExtend h_cof hf_comp y) = y :=
  ext fun γ' ↦ cofinalExtend_apply_coe h_cof hf_comp y γ'

@[simp, grind =]
lemma cofinalExtend_restrict (x : DirectedInverseLimit P f) :
    cofinalExtend h_cof hf_comp (restrict Γ' x) = x :=
  ext fun γ ↦ x.bond (h_cof γ).choose_spec.2

/-- Set-theoretic bijection between a directed inverse limit over $\Gamma$ and its restriction to a
cofinal subset $\Gamma' \subseteq \Gamma$. Note that the identity-bonding-map axiom
$f_{\gamma \le \gamma} = \mathrm{id}$ is not required because every coherent thread automatically
satisfies $f_{\gamma' \le \gamma'}(y_{\gamma'}) = y_{\gamma'}$. -/
noncomputable def cofinalEquiv :
    DirectedInverseLimit P f ≃
      DirectedInverseLimit (fun γ' : Γ' ↦ P γ'.val) (fun _ _ h ↦ f h) where
  toFun := restrict Γ'
  invFun := cofinalExtend h_cof hf_comp
  left_inv := cofinalExtend_restrict h_cof hf_comp
  right_inv := restrict_cofinalExtend h_cof hf_comp

/-- Definitional unfolding of `Topology.DirectedInverseLimit.cofinalEquiv`. -/
lemma cofinalEquiv_def :
    cofinalEquiv (P := P) (f := f) h_cof hf_comp =
      { toFun := restrict Γ'
        invFun := cofinalExtend h_cof hf_comp
        left_inv := cofinalExtend_restrict h_cof hf_comp
        right_inv := restrict_cofinalExtend h_cof hf_comp } := rfl

@[simp, grind =]
lemma cofinalEquiv_apply (x : DirectedInverseLimit P f) (γ' : Γ') :
    (cofinalEquiv h_cof hf_comp x).val γ' = x.val γ'.val := rfl

@[simp, grind =]
lemma cofinalEquiv_symm_apply
    (y : DirectedInverseLimit (fun γ' : Γ' ↦ P γ'.val) (fun _ _ h ↦ f h)) (γ : Γ) :
    ((cofinalEquiv h_cof hf_comp).symm y).val γ = (cofinalExtend h_cof hf_comp y).val γ := rfl

section CofinalHomeo

variable [∀ γ, TopologicalSpace (P γ)]
  (hf_cont : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂), Continuous (f h))

include hf_cont

/-- Extending coherent threads from a cofinal subset is continuous whenever every bonding map
$f_{\gamma_1 \le \gamma_2}$ is continuous. -/
@[fun_prop]
lemma continuous_cofinalExtend :
    Continuous (cofinalExtend (P := P) (f := f) h_cof hf_comp) := by
  refine (continuous_pi fun γ ↦ ?_).subtype_mk _
  exact (hf_cont (h_cof γ).choose_spec.2).comp
    (continuous_proj (⟨(h_cof γ).choose, (h_cof γ).choose_spec.1⟩ : Γ'))

/-- Canonical homeomorphism between a directed topological inverse limit over $\Gamma$ and its
restriction to a cofinal subset $\Gamma' \subseteq \Gamma$. Holds for arbitrary topological spaces
$P_\gamma$ (without compactness or Hausdorff assumptions) and continuous composable bonding maps. -/
noncomputable def cofinalHomeomorph :
    DirectedInverseLimit P f ≃ₜ
      DirectedInverseLimit (fun γ' : Γ' ↦ P γ'.val) (fun _ _ h ↦ f h) where
  toEquiv := cofinalEquiv h_cof hf_comp
  continuous_toFun := continuous_restrict Γ'
  continuous_invFun := continuous_cofinalExtend h_cof hf_comp hf_cont

/-- Definitional unfolding of `Topology.DirectedInverseLimit.cofinalHomeomorph`. -/
lemma cofinalHomeomorph_def :
    cofinalHomeomorph (P := P) (f := f) h_cof hf_comp hf_cont =
      { toEquiv := cofinalEquiv h_cof hf_comp
        continuous_toFun := continuous_restrict Γ'
        continuous_invFun := continuous_cofinalExtend h_cof hf_comp hf_cont } := rfl

@[simp, grind =]
lemma cofinalHomeomorph_apply (x : DirectedInverseLimit P f) (γ' : Γ') :
    (cofinalHomeomorph h_cof hf_comp hf_cont x).val γ' = x.val γ'.val := rfl

@[simp, grind =]
lemma cofinalHomeomorph_symm_apply
    (y : DirectedInverseLimit (fun γ' : Γ' ↦ P γ'.val) (fun _ _ h ↦ f h)) (γ : Γ) :
    ((cofinalHomeomorph h_cof hf_comp hf_cont).symm y).val γ =
      (cofinalExtend h_cof hf_comp y).val γ := rfl

/-- Coordinate formula for the inverse of `Topology.DirectedInverseLimit.cofinalHomeomorph` using
any cofinal upper bound $\gamma' \in \Gamma'$ with $\gamma \le \gamma'$. -/
lemma cofinalHomeomorph_symm_apply_of_le
    (y : DirectedInverseLimit (fun γ' : Γ' ↦ P γ'.val) (fun _ _ h ↦ f h))
    {γ : Γ} {γ' : Γ'} (h : γ ≤ γ'.val) :
    ((cofinalHomeomorph h_cof hf_comp hf_cont).symm y).val γ = f h (y.val γ') :=
  cofinalExtend_apply_of_le h_cof hf_comp y h

end CofinalHomeo

end CofinalExtend

end Cofinal

section Lift

variable {Γ : Type*} [Preorder Γ] {P : Γ → Type*}
  {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
  {Z : Type*} (φ : ∀ γ : Γ, Z → P γ)
  (hφ : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂) (z : Z), f h (φ γ₂ z) = φ γ₁ z)

include hφ

/-- Universal cone lift $Z \to \varprojlim_{\gamma \in \Gamma} P_\gamma$ induced by a compatible
family of maps $\varphi_\gamma \colon Z \to P_\gamma$ satisfying
$f_{\gamma_1 \le \gamma_2}(\varphi_{\gamma_2}(z)) = \varphi_{\gamma_1}(z)$ for all
$\gamma_1 \le \gamma_2$. -/
def lift (z : Z) : DirectedInverseLimit P f :=
  ⟨fun γ ↦ φ γ z, fun _ _ h ↦ hφ h z⟩

/-- Definitional unfolding of `Topology.DirectedInverseLimit.lift`. -/
lemma lift_def :
    lift φ hφ = fun z ↦ ⟨fun γ ↦ φ γ z, fun _ _ h ↦ hφ h z⟩ := rfl

@[simp, grind =]
lemma lift_apply (z : Z) (γ : Γ) : (lift φ hφ z).val γ = φ γ z := rfl

@[simp, grind =]
lemma proj_comp_lift (γ : Γ) : proj γ ∘ lift φ hφ = φ γ := rfl

/-- Uniqueness of the universal cone lift into `Topology.DirectedInverseLimit P f`. -/
theorem lift_unique {g : Z → DirectedInverseLimit P f}
    (hg : ∀ (γ : Γ) (z : Z), (g z).val γ = φ γ z) : g = lift φ hφ :=
  funext fun z ↦ ext fun γ ↦ hg γ z

/-- Universal property of `Topology.DirectedInverseLimit P f`: every compatible family of maps
$\varphi_\gamma \colon Z \to P_\gamma$ factors uniquely through the coordinate projections. -/
theorem existsUnique_lift :
    ∃! g : Z → DirectedInverseLimit P f, ∀ γ : Γ, proj γ ∘ g = φ γ :=
  ⟨lift φ hφ, fun _ ↦ rfl, fun _ hg ↦ lift_unique φ hφ fun γ z ↦ congrFun (hg γ) z⟩

/-- The universal lift `lift φ hφ` is injective if and only if the family $(\varphi_\gamma)$
separates points of $Z$. -/
lemma injective_lift_iff :
    Function.Injective (lift φ hφ) ↔ ∀ z₁ z₂ : Z, (∀ γ : Γ, φ γ z₁ = φ γ z₂) → z₁ = z₂ := by
  refine ⟨fun hinj z₁ z₂ h ↦ hinj (ext h), fun h z₁ z₂ heq ↦ h z₁ z₂ fun γ ↦ ?_⟩
  exact congrArg (fun x : DirectedInverseLimit P f ↦ x.val γ) heq

lemma ker_lift_iff {z₁ z₂ : Z} :
    Setoid.ker (lift φ hφ) z₁ z₂ ↔ ∀ γ : Γ, φ γ z₁ = φ γ z₂ := by
  simp only [Setoid.ker_def, DirectedInverseLimit.ext_iff, lift_apply]

section LiftTopology

variable [TopologicalSpace Z] [∀ γ, TopologicalSpace (P γ)]

/-- The universal lift `lift φ hφ` is continuous if and only if every coordinate map
$\varphi_\gamma \colon Z \to P_\gamma$ is continuous. -/
theorem continuous_lift_iff : Continuous (lift φ hφ) ↔ ∀ γ : Γ, Continuous (φ γ) := by
  refine ⟨fun hcont γ ↦ ?_, fun hcont ↦ (continuous_pi hcont).subtype_mk _⟩
  rw [← proj_comp_lift φ hφ γ]
  exact (continuous_proj γ).comp hcont

/-- If every coordinate map $\varphi_\gamma \colon Z \to P_\gamma$ is continuous, then the universal
lift `lift φ hφ` is continuous. -/
@[fun_prop]
theorem continuous_lift (hφ_cont : ∀ γ : Γ, Continuous (φ γ)) : Continuous (lift φ hφ) :=
  (continuous_lift_iff φ hφ).mpr hφ_cont

/-- Surjectivity of a compatible lift from a compact space $Z$ into a directed inverse limit of
$T_1$ spaces: if every $\varphi_\gamma \colon Z \to P_\gamma$ is continuous and surjective, then the
induced map `lift φ hφ : Z → DirectedInverseLimit P f` is surjective. Proved via the finite
intersection property for the downward-directed family of compact closed fibres
$\varphi_\gamma^{-1}(\{x_\gamma\})$. Continuity of the bonding maps is not needed. -/
theorem surjective_lift [IsDirected Γ (· ≤ ·)] [Nonempty Γ] [CompactSpace Z] [∀ γ, T1Space (P γ)]
    (hφ_cont : ∀ γ : Γ, Continuous (φ γ)) (hφ_surj : ∀ γ : Γ, Function.Surjective (φ γ)) :
    Function.Surjective (lift φ hφ) := by
  intro x
  let F : Γ → Set Z := fun γ ↦ φ γ ⁻¹' {x.val γ}
  have hF_dir : Directed (· ⊇ ·) F := by
    intro γ₁ γ₂
    obtain ⟨γ₃, h₁, h₂⟩ := directed_of (· ≤ ·) γ₁ γ₂
    refine ⟨γ₃, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · change φ γ₁ z = x.val γ₁
      calc
        φ γ₁ z = f h₁ (φ γ₃ z) := (hφ h₁ z).symm
        _ = f h₁ (x.val γ₃) := congrArg (f h₁) hz
        _ = x.val γ₁ := x.bond h₁
    · change φ γ₂ z = x.val γ₂
      calc
        φ γ₂ z = f h₂ (φ γ₃ z) := (hφ h₂ z).symm
        _ = f h₂ (x.val γ₃) := congrArg (f h₂) hz
        _ = x.val γ₂ := x.bond h₂
  have hF_ne : ∀ γ : Γ, (F γ).Nonempty := fun γ ↦ by
    obtain ⟨z, hz⟩ := hφ_surj γ (x.val γ)
    exact ⟨z, hz⟩
  have hF_closed : ∀ γ : Γ, IsClosed (F γ) := fun γ ↦
    isClosed_singleton.preimage (hφ_cont γ)
  have hF_compact : ∀ γ : Γ, IsCompact (F γ) := fun γ ↦
    (hF_closed γ).isCompact
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    F hF_dir hF_ne hF_compact hF_closed
  refine ⟨z, ext fun γ ↦ ?_⟩
  exact Set.mem_iInter.mp hz γ

section LiftHomeo

variable [IsDirected Γ (· ≤ ·)] [Nonempty Γ] [CompactSpace Z] [∀ γ, T2Space (P γ)]
  (hφ_cont : ∀ γ : Γ, Continuous (φ γ)) (hφ_surj : ∀ γ : Γ, Function.Surjective (φ γ))
  (hinj : Function.Injective (lift φ hφ))

include hφ_cont hφ_surj hinj

/-- If $Z$ is compact, every $P_\gamma$ is Hausdorff, $\Gamma$ is nonempty and directed, and a
compatible family of continuous surjections $\varphi_\gamma \colon Z \to P_\gamma$ induces an
injective lift, then `lift φ hφ` upgrades to a homeomorphism $Z \simeq_t \varprojlim P_\gamma$. -/
noncomputable def liftHomeomorph : Z ≃ₜ DirectedInverseLimit P f :=
  (continuous_lift φ hφ hφ_cont).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (lift φ hφ) ⟨hinj, surjective_lift φ hφ hφ_cont hφ_surj⟩)

/-- Definitional unfolding of `Topology.DirectedInverseLimit.liftHomeomorph`. -/
lemma liftHomeomorph_def :
    liftHomeomorph φ hφ hφ_cont hφ_surj hinj =
      (continuous_lift φ hφ hφ_cont).homeoOfEquivCompactToT2
        (f := Equiv.ofBijective (lift φ hφ) ⟨hinj, surjective_lift φ hφ hφ_cont hφ_surj⟩) := rfl

@[simp, grind =]
lemma liftHomeomorph_apply (z : Z) :
    liftHomeomorph φ hφ hφ_cont hφ_surj hinj z = lift φ hφ z := rfl

@[simp, grind =]
lemma liftHomeomorph_symm_apply_lift (z : Z) :
    (liftHomeomorph φ hφ hφ_cont hφ_surj hinj).symm (lift φ hφ z) = z :=
  (liftHomeomorph φ hφ hφ_cont hφ_surj hinj).symm_apply_eq.mpr rfl

end LiftHomeo

end LiftTopology

end Lift

end DirectedInverseLimit

section QuotientKer

section General

variable {Z Y : Type*} [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace Y] [T2Space Y]
  {g : Z → Y} (hg_cont : Continuous g) (hg_surj : Function.Surjective g)

include hg_cont hg_surj

/-- A continuous surjection $g \colon Z \to Y$ from a compact space $Z$ onto a Hausdorff space $Y$
induces a canonical homeomorphism `Quotient (Setoid.ker g) ≃ₜ Y` from the fibre quotient of $Z$
onto $Y$. -/
noncomputable def quotientKerHomeomorphOfSurjective : Quotient (Setoid.ker g) ≃ₜ Y :=
  (hg_cont.quotient_lift (s := Setoid.ker g) fun _ _ h ↦ h).homeoOfEquivCompactToT2
    (f := Setoid.quotientKerEquivOfSurjective g hg_surj)

/-- Definitional unfolding of `Topology.quotientKerHomeomorphOfSurjective`. -/
lemma quotientKerHomeomorphOfSurjective_def :
    quotientKerHomeomorphOfSurjective hg_cont hg_surj =
      (hg_cont.quotient_lift (s := Setoid.ker g) fun _ _ h ↦ h).homeoOfEquivCompactToT2
        (f := Setoid.quotientKerEquivOfSurjective g hg_surj) := rfl

@[simp, grind =]
lemma quotientKerHomeomorphOfSurjective_mk (z : Z) :
    quotientKerHomeomorphOfSurjective hg_cont hg_surj (Quotient.mk (Setoid.ker g) z) = g z := rfl

@[simp]
lemma quotientKerHomeomorphOfSurjective_symm_apply_apply (z : Z) :
    (quotientKerHomeomorphOfSurjective hg_cont hg_surj).symm (g z) =
      Quotient.mk (Setoid.ker g) z :=
  (quotientKerHomeomorphOfSurjective hg_cont hg_surj).symm_apply_eq.mpr rfl

end General

namespace DirectedInverseLimit

variable {Γ : Type*} [Preorder Γ] [IsDirected Γ (· ≤ ·)] [Nonempty Γ]
  {P : Γ → Type*} {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
  {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
  [∀ γ, TopologicalSpace (P γ)] [∀ γ, T2Space (P γ)]
  (φ : ∀ γ : Γ, Z → P γ)
  (hφ : ∀ ⦃γ₁ γ₂ : Γ⦄ (h : γ₁ ≤ γ₂) (z : Z), f h (φ γ₂ z) = φ γ₁ z)
  (hφ_cont : ∀ γ : Γ, Continuous (φ γ)) (hφ_surj : ∀ γ : Γ, Function.Surjective (φ γ))

include hφ_cont hφ_surj

/-- Fibre-quotient homeomorphism `Quotient (Setoid.ker (lift φ hφ)) ≃ₜ DirectedInverseLimit P f`
induced by a compatible family of continuous surjections from a compact space $Z$ onto a directed
inverse system of Hausdorff spaces. -/
noncomputable def quotientKerHomeomorph :
    Quotient (Setoid.ker (lift φ hφ)) ≃ₜ DirectedInverseLimit P f :=
  quotientKerHomeomorphOfSurjective (continuous_lift φ hφ hφ_cont)
    (surjective_lift φ hφ hφ_cont hφ_surj)

/-- Definitional unfolding of `Topology.DirectedInverseLimit.quotientKerHomeomorph`. -/
lemma quotientKerHomeomorph_def :
    quotientKerHomeomorph φ hφ hφ_cont hφ_surj =
      quotientKerHomeomorphOfSurjective (continuous_lift φ hφ hφ_cont)
        (surjective_lift φ hφ hφ_cont hφ_surj) := rfl

@[simp, grind =]
lemma quotientKerHomeomorph_mk (z : Z) :
    quotientKerHomeomorph φ hφ hφ_cont hφ_surj
      (Quotient.mk (Setoid.ker (lift φ hφ)) z) = lift φ hφ z := rfl

@[simp, grind =]
lemma quotientKerHomeomorph_symm_apply_lift (z : Z) :
    (quotientKerHomeomorph φ hφ hφ_cont hφ_surj).symm (lift φ hφ z) =
      Quotient.mk (Setoid.ker (lift φ hφ)) z :=
  quotientKerHomeomorphOfSurjective_symm_apply_apply _ _ z

end DirectedInverseLimit

end QuotientKer

namespace DirectedInverseLimit

section Const

/-- In a constant inverse system over a directed preorder with identity bonding maps, all
coordinates of any coherent thread are equal. -/
lemma const_coord_eq {Γ X : Type*} [Preorder Γ] [IsDirected Γ (· ≤ ·)]
    (x : DirectedInverseLimit (fun _ : Γ ↦ X) (fun _ _ _ ↦ id)) (γ₁ γ₂ : Γ) :
    x.val γ₁ = x.val γ₂ := by
  obtain ⟨γ₃, h₁, h₂⟩ := directed_of (· ≤ ·) γ₁ γ₂
  calc
    x.val γ₁ = x.val γ₃ := (x.bond h₁).symm
    _ = x.val γ₂ := x.bond h₂

variable (Γ X : Type*) [Preorder Γ] [IsDirected Γ (· ≤ ·)] [Nonempty Γ]

/-- Canonical bijection between the directed inverse limit of a constant system with identity
bonding maps over a nonempty directed preorder $\Gamma$ and the fibre $X$. -/
noncomputable def equivConst :
    DirectedInverseLimit (fun _ : Γ ↦ X) (fun _ _ _ ↦ id) ≃ X where
  toFun x := x.val (Classical.arbitrary Γ)
  invFun a := ⟨fun _ ↦ a, fun _ _ _ ↦ rfl⟩
  left_inv x := ext fun γ ↦ const_coord_eq x (Classical.arbitrary Γ) γ
  right_inv _ := rfl

/-- Definitional unfolding of `Topology.DirectedInverseLimit.equivConst`. -/
lemma equivConst_def :
    equivConst Γ X =
      { toFun := fun x ↦ x.val (Classical.arbitrary Γ)
        invFun := fun a ↦ ⟨fun _ ↦ a, fun _ _ _ ↦ rfl⟩
        left_inv := fun x ↦ ext fun γ ↦ const_coord_eq x (Classical.arbitrary Γ) γ
        right_inv := fun _ ↦ rfl } := rfl

/-- Evaluating `Topology.DirectedInverseLimit.equivConst` agrees with every coordinate projection
$x_\gamma$. -/
lemma equivConst_apply_eq
    (x : DirectedInverseLimit (fun _ : Γ ↦ X) (fun _ _ _ ↦ id)) (γ : Γ) :
    equivConst Γ X x = x.val γ :=
  const_coord_eq x (Classical.arbitrary Γ) γ

@[simp, grind =]
lemma equivConst_symm_apply (a : X) (γ : Γ) :
    ((equivConst Γ X).symm a).val γ = a := rfl

/-- The directed inverse limit of a constant system on a nontrivial type over a nonempty directed
preorder is nontrivial. -/
instance instNontrivialConst [Nontrivial X] :
    Nontrivial (DirectedInverseLimit (fun _ : Γ ↦ X) (fun _ _ _ ↦ id)) :=
  (equivConst Γ X).symm.injective.nontrivial

section ConstTopology

variable [TopologicalSpace X]

/-- Canonical homeomorphism between the directed inverse limit of a constant topological system
with identity bonding maps over a nonempty directed preorder $\Gamma$ and the space $X$. -/
noncomputable def homeomorphConst :
    DirectedInverseLimit (fun _ : Γ ↦ X) (fun _ _ _ ↦ id) ≃ₜ X where
  toEquiv := equivConst Γ X
  continuous_toFun := continuous_proj (Classical.arbitrary Γ)
  continuous_invFun := (continuous_pi fun _ ↦ continuous_id).subtype_mk _

/-- Definitional unfolding of `Topology.DirectedInverseLimit.homeomorphConst`. -/
lemma homeomorphConst_def :
    homeomorphConst Γ X =
      { toEquiv := equivConst Γ X
        continuous_toFun := continuous_proj (Classical.arbitrary Γ)
        continuous_invFun := (continuous_pi fun _ ↦ continuous_id).subtype_mk _ } := rfl

/-- Evaluating `Topology.DirectedInverseLimit.homeomorphConst` agrees with every coordinate
projection $x_\gamma$. -/
lemma homeomorphConst_apply_eq
    (x : DirectedInverseLimit (fun _ : Γ ↦ X) (fun _ _ _ ↦ id)) (γ : Γ) :
    homeomorphConst Γ X x = x.val γ :=
  const_coord_eq x (Classical.arbitrary Γ) γ

@[simp, grind =]
lemma homeomorphConst_symm_apply (a : X) (γ : Γ) :
    ((homeomorphConst Γ X).symm a).val γ = a := rfl

end ConstTopology

end Const

section Witnesses

/-- Positive and negative membership witnesses on the nontrivial carrier `ℕ → Bool`: the constant
`false` and `true` sequences belong to `DirectedInverseLimitSet (fun _ : ℕ ↦ Bool) (fun _ _ _ ↦ id)`
(witnessing nontriviality), while the indicator of `0` fails coherence and lies outside the set. -/
theorem exists_mem_and_not_mem_directedInverseLimitSet_nat_bool :
    ∃ (x₁ x₂ y : ℕ → Bool),
      x₁ ≠ x₂ ∧
      x₁ ∈ DirectedInverseLimitSet (fun _ : ℕ ↦ Bool) (fun _ _ _ ↦ id) ∧
      x₂ ∈ DirectedInverseLimitSet (fun _ : ℕ ↦ Bool) (fun _ _ _ ↦ id) ∧
      y ∉ DirectedInverseLimitSet (fun _ : ℕ ↦ Bool) (fun _ _ _ ↦ id) := by
  refine ⟨fun _ ↦ false, fun _ ↦ true, fun n ↦ decide (n = 0), ?_, fun _ _ _ ↦ rfl,
    fun _ _ _ ↦ rfl, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · intro hy
    have h01 := hy (Nat.zero_le 1)
    simp at h01

/-- Positive cofinal homeomorphism witness on `ℕ` with the cofinal subset of even natural numbers
and nontrivial fibre `Bool`. -/
theorem exists_cofinalHomeomorph_nat_even_bool :
    Nontrivial (DirectedInverseLimit (fun _ : ℕ ↦ Bool) (fun _ _ _ ↦ id)) ∧
      Nonempty (DirectedInverseLimit (fun _ : ℕ ↦ Bool) (fun _ _ _ ↦ id) ≃ₜ
        DirectedInverseLimit (fun _ : {n : ℕ | ∃ k, n = 2 * k} ↦ Bool) (fun _ _ _ ↦ id)) := by
  refine ⟨inferInstance, ⟨cofinalHomeomorph (Γ' := {n : ℕ | ∃ k, n = 2 * k}) ?_ ?_ ?_⟩⟩
  · intro n
    exact ⟨2 * n, ⟨n, rfl⟩, Nat.le_mul_of_pos_left n (by decide)⟩
  · intro _ _ _ _ _ _
    rfl
  · intro _ _ _
    exact continuous_id

/-- Sharpness witness for `cofinalHomeomorph`: dropping cofinality (restricting `ℕ` to `{0}`) for
a continuous functorial `Bool`-valued inverse system causes `restrict {0}` to fail both injectivity
and surjectivity, even though every fibre is finite, compact, Hausdorff, and nontrivial. -/
theorem exists_not_injective_and_not_surjective_restrict_noncofinal_nat_bool :
    ∃ (f : ∀ ⦃m n : ℕ⦄, m ≤ n → Bool → Bool),
      (∀ (n : ℕ) (b : Bool), f (le_refl n) b = b) ∧
      (∀ ⦃k m n : ℕ⦄ (h₁ : k ≤ m) (h₂ : m ≤ n) (b : Bool),
        f (h₁.trans h₂) b = f h₁ (f h₂ b)) ∧
      (∀ ⦃m n : ℕ⦄ (h : m ≤ n), Continuous (f h)) ∧
      Nontrivial (DirectedInverseLimit (fun _ : ℕ ↦ Bool) f) ∧
      ¬ Function.Injective (restrict (P := fun _ : ℕ ↦ Bool) (f := f) ({0} : Set ℕ)) ∧
      ¬ Function.Surjective (restrict (P := fun _ : ℕ ↦ Bool) (f := f) ({0} : Set ℕ)) := by
  let f : ∀ ⦃m n : ℕ⦄, m ≤ n → Bool → Bool :=
    fun ⦃m n⦄ _ b ↦ if m = 0 ∧ m ≠ n then false else b
  have hf_id : ∀ (n : ℕ) (b : Bool), f (le_refl n) b = b := fun n b ↦ by
    simp [f]
  have hf_comp : ∀ ⦃k m n : ℕ⦄ (h₁ : k ≤ m) (h₂ : m ≤ n) (b : Bool),
      f (h₁.trans h₂) b = f h₁ (f h₂ b) := by
    intro k m n h₁ h₂ b
    by_cases hk0 : k = 0
    · subst hk0
      by_cases hm0 : m = 0
      · subst hm0
        simp [f]
      · have hn0 : 0 ≠ n := fun h ↦ hm0 (Nat.le_zero.mp (h ▸ h₂))
        simp [f, Ne.symm hm0, hn0]
    · have hm0 : m ≠ 0 := fun h ↦ hk0 (Nat.le_zero.mp (h ▸ h₁))
      simp [f, hk0, hm0]
  have hf_cont : ∀ ⦃m n : ℕ⦄ (h : m ≤ n), Continuous (f h) := fun _ _ _ ↦
    continuous_of_discreteTopology
  let xFalse : DirectedInverseLimit (fun _ : ℕ ↦ Bool) f :=
    ⟨fun _ ↦ false, fun ⦃m n⦄ _ ↦ by
      by_cases h : m = 0 ∧ m ≠ n <;> simp [f, h]⟩
  let xTrue : DirectedInverseLimit (fun _ : ℕ ↦ Bool) f :=
    ⟨fun n ↦ decide (n ≠ 0), fun ⦃m n⦄ hmn ↦ by
      by_cases hm0 : m = 0
      · subst hm0
        by_cases hn0 : n = 0
        · subst hn0; simp [f]
        · simp [f, Ne.symm hn0]
      · have hn0 : n ≠ 0 := fun h ↦ hm0 (Nat.le_zero.mp (h ▸ hmn))
        simp [f, hm0, hn0]⟩
  have hne : xFalse ≠ xTrue := by
    intro heq
    have h1 := congrArg (fun x : DirectedInverseLimit (fun _ : ℕ ↦ Bool) f ↦ x.val 1) heq
    simp [xFalse, xTrue] at h1
  have hnotinj :
      ¬ Function.Injective (restrict (P := fun _ : ℕ ↦ Bool) (f := f) ({0} : Set ℕ)) := by
    intro hinj
    apply hne
    apply hinj
    ext ⟨n, hn⟩
    obtain rfl : n = 0 := Set.mem_singleton_iff.mp hn
    rfl
  have hnotsurj :
      ¬ Function.Surjective (restrict (P := fun _ : ℕ ↦ Bool) (f := f) ({0} : Set ℕ)) := by
    intro hsurj
    let yTrue : DirectedInverseLimit (fun _ : ({0} : Set ℕ) ↦ Bool) (fun _ _ h ↦ f h) :=
      ⟨fun _ ↦ true, fun ⦃a b⦄ _ ↦ by
        have ha : a.val = 0 := Set.mem_singleton_iff.mp a.property
        have hb : b.val = 0 := Set.mem_singleton_iff.mp b.property
        simp [f, ha, hb]⟩
    obtain ⟨x, hx⟩ := hsurj yTrue
    have hx0 : x.val 0 = true := by
      simpa [yTrue] using
        congrArg (fun y : DirectedInverseLimit (fun _ : ({0} : Set ℕ) ↦ Bool) (fun _ _ h ↦ f h) ↦
          y.val ⟨0, Set.mem_singleton 0⟩) hx
    have h01 : f (Nat.zero_le 1) (x.val 1) = x.val 0 := x.bond (Nat.zero_le 1)
    simp [f, hx0] at h01
  exact ⟨f, hf_id, hf_comp, hf_cont, ⟨⟨xFalse, xTrue, hne⟩⟩, hnotinj, hnotsurj⟩

/-- Positive witness for `surjective_lift` and `quotientKerHomeomorph` on the compact Hausdorff
space `Bool × Bool` projecting onto the constant `ℕ`-indexed `Bool` inverse limit. -/
theorem exists_quotientKerHomeomorph_prod_bool :
    Function.Surjective
        (lift (Γ := ℕ) (P := fun _ ↦ Bool) (f := fun _ _ _ ↦ id)
          (fun _ ↦ (Prod.fst : Bool × Bool → Bool)) (fun _ _ _ _ ↦ rfl)) ∧
      Nonempty (Quotient (Setoid.ker
        (lift (Γ := ℕ) (P := fun _ ↦ Bool) (f := fun _ _ _ ↦ id)
          (fun _ ↦ (Prod.fst : Bool × Bool → Bool)) (fun _ _ _ _ ↦ rfl))) ≃ₜ
        DirectedInverseLimit (fun _ : ℕ ↦ Bool) (fun _ _ _ ↦ id)) := by
  have hcont : ∀ _ : ℕ, Continuous (Prod.fst : Bool × Bool → Bool) := fun _ ↦ continuous_fst
  have hsurj : ∀ _ : ℕ, Function.Surjective (Prod.fst : Bool × Bool → Bool) := fun _ b ↦
    ⟨(b, false), rfl⟩
  exact ⟨surjective_lift (fun _ ↦ Prod.fst) (fun _ _ _ _ ↦ rfl) hcont hsurj,
    ⟨quotientKerHomeomorph (fun _ ↦ Prod.fst) (fun _ _ _ _ ↦ rfl) hcont hsurj⟩⟩

/-- Sharpness witness for `surjective_lift`: dropping compactness of the domain `Z = ℕ` allows a
compatible family of continuous surjections $\varphi_n \colon \mathbb{N} \to \mathrm{Fin}(n + 1)$
into a continuous functorial inverse system of finite compact Hausdorff spaces whose universal lift
fails to be surjective. -/
theorem exists_not_surjective_lift_noncompact_nat :
    ∃ (f : ∀ ⦃m n : ℕ⦄, m ≤ n → Fin (n + 1) → Fin (m + 1))
      (φ : ∀ n : ℕ, ℕ → Fin (n + 1))
      (hφ : ∀ ⦃m n : ℕ⦄ (h : m ≤ n) (k : ℕ), f h (φ n k) = φ m k),
      (∀ (n : ℕ) (x : Fin (n + 1)), f (le_refl n) x = x) ∧
      (∀ ⦃k m n : ℕ⦄ (h₁ : k ≤ m) (h₂ : m ≤ n) (x : Fin (n + 1)),
        f (h₁.trans h₂) x = f h₁ (f h₂ x)) ∧
      (∀ ⦃m n : ℕ⦄ (h : m ≤ n), Continuous (f h)) ∧
      (∀ n : ℕ, Continuous (φ n)) ∧
      (∀ n : ℕ, Function.Surjective (φ n)) ∧
      ¬ Function.Surjective (lift φ hφ) := by
  let f : ∀ ⦃m n : ℕ⦄, m ≤ n → Fin (n + 1) → Fin (m + 1) :=
    fun ⦃m _⦄ _ x ↦ ⟨min x.val m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  let φ : ∀ n : ℕ, ℕ → Fin (n + 1) :=
    fun n k ↦ ⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hφ : ∀ ⦃m n : ℕ⦄ (h : m ≤ n) (k : ℕ), f h (φ n k) = φ m k := by
    intro m n h k
    apply Fin.ext
    simp [f, φ, Nat.min_assoc, Nat.min_eq_right h]
  have hf_id : ∀ (n : ℕ) (x : Fin (n + 1)), f (le_refl n) x = x := by
    intro n x
    apply Fin.ext
    exact Nat.min_eq_left (Nat.lt_succ_iff.mp x.isLt)
  have hf_comp : ∀ ⦃k m n : ℕ⦄ (h₁ : k ≤ m) (h₂ : m ≤ n) (x : Fin (n + 1)),
      f (h₁.trans h₂) x = f h₁ (f h₂ x) := by
    intro k m n h₁ _ x
    apply Fin.ext
    simp [f, Nat.min_assoc, Nat.min_eq_right h₁]
  have hf_cont : ∀ ⦃m n : ℕ⦄ (h : m ≤ n), Continuous (f h) := fun _ _ _ ↦
    continuous_of_discreteTopology
  have hφ_cont : ∀ n : ℕ, Continuous (φ n) := fun _ ↦ continuous_of_discreteTopology
  have hφ_surj : ∀ n : ℕ, Function.Surjective (φ n) := fun n x ↦
    ⟨x.val, Fin.ext (Nat.min_eq_left (Nat.lt_succ_iff.mp x.isLt))⟩
  have hnotsurj : ¬ Function.Surjective (lift φ hφ) := by
    intro hsurj
    let xTop : DirectedInverseLimit (fun n : ℕ ↦ Fin (n + 1)) f :=
      ⟨fun n ↦ ⟨n, Nat.lt_succ_self n⟩, fun ⦃m n⦄ hmn ↦
        Fin.ext (Nat.min_eq_right hmn)⟩
    obtain ⟨k, hk⟩ := hsurj xTop
    have hval := congrArg (fun x : DirectedInverseLimit (fun n : ℕ ↦ Fin (n + 1)) f ↦
      (x.val (k + 1)).val) hk
    simp only [lift_apply, φ, xTop, Nat.min_eq_left (Nat.le_succ k)] at hval
    exact Nat.ne_of_lt (Nat.lt_succ_self k) hval
  exact ⟨f, φ, hφ, hf_id, hf_comp, hf_cont, hφ_cont, hφ_surj, hnotsurj⟩

end Witnesses

end DirectedInverseLimit

end Topology
