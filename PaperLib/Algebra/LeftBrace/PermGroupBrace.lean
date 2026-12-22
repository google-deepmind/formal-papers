module

public import PaperLib.Algebra.LeftBrace.CycleSetBrace

/-!
# Associated Permutation Group Left Braces and Socle Isomorphisms

This module constructs the canonical left brace structure `YangBaxter.CycleSet.PermGroupBrace` on
the associated permutation group $\mathcal{G}(X) \le \mathrm{Sym}(X)$ of any non-degenerate cycle
set $(X, \cdot)$ (with multiplicative group operation given literally by permutation composition),
establishes the fundamental $\lambda$-action and additive generation formulas, proves that
$\mathrm{Soc}(\mathcal{G}(X)) = \{\mathrm{id}_X\}$ whenever $X$ is irretractable, and proves the
canonical left brace isomorphism $A / \mathrm{Soc}(A) \cong \mathcal{G}(A)$ for every left brace
$A$.

## Main declarations

- `YangBaxter.CycleSet.PermGroupBrace`, `YangBaxter.CycleSet.PermGroupBrace.instGroup`,
  `YangBaxter.CycleSet.PermGroupBrace.instLeftBrace`,
  `YangBaxter.CycleSet.PermGroupBrace.mulEquiv`: the associated permutation group left brace
  $(\mathcal{G}(X), +, \circ)$ whose multiplicative group is `YangBaxter.CycleSet.permGroup X`.
- `YangBaxter.CycleSet.PermGroupBrace.ofSigma`,
  `YangBaxter.CycleSet.PermGroupBrace.ofSigmaInv`,
  `YangBaxter.CycleSet.PermGroupBrace.structureToPermGroupBrace`,
  `YangBaxter.CycleSet.PermGroupBrace.lambda_ofSigmaInv`,
  `YangBaxter.CycleSet.PermGroupBrace.addSubgroup_closure_range_ofSigmaInv`,
  `YangBaxter.CycleSet.PermGroupBrace.ofSigma_eq_neg_ofSigmaInv_sq`,
  `YangBaxter.CycleSet.PermGroupBrace.range_sub_ofSigma_eq_range_sub_ofSigmaInv`: canonical
  generators, quotient homomorphism from $G(X)$, $\lambda$-action formula, and additive identities.
- `YangBaxter.CycleSet.PermGroupBrace.socle_eq_bot_of_isIrretractable`: triviality of
  $\mathrm{Soc}(\mathcal{G}(X))$ for irretractable non-degenerate cycle sets.
- `LeftBrace.quotientSocleEquivPermGroupBrace`, `LeftBrace.quotientSocleEquivPermGroupBrace_mk`:
  the canonical left brace isomorphism $A / \mathrm{Soc}(A) \cong \mathcal{G}(A)$.

## References

* Marco Castelli, *A characterization of finite simple set-theoretic solutions of the
  Yang-Baxter equation*, arXiv:2203.16693 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped LeftBrace

namespace YangBaxter.CycleSet

/-- The **associated permutation group left brace** $(\mathcal{G}(X), +, \circ)$ of a cycle set
$X$, carried by `YangBaxter.CycleSet.permGroup X` with multiplicative operation given by
permutation composition. -/
structure PermGroupBrace (X : Type*) [CycleSet X] where
  /-- Wrap an element of `permGroup X` into `PermGroupBrace X`. -/
  ofPermGroup ::
  /-- Underlying element of `YangBaxter.CycleSet.permGroup X`. -/
  toPermGroup : permGroup X

namespace PermGroupBrace

variable {X : Type*} [CycleSet X]

/-- Extensionality for `PermGroupBrace X`. -/
@[ext]
theorem ext {g h : PermGroupBrace X} (hgh : g.toPermGroup = h.toPermGroup) : g = h := by
  cases g
  cases h
  cases hgh
  rfl

/-- Underlying permutation in `Equiv.Perm X`. -/
@[expose]
def toPerm (g : PermGroupBrace X) : Equiv.Perm X := g.toPermGroup.val

/-- Definitional equality for `PermGroupBrace.toPerm`. -/
theorem toPerm_def (g : PermGroupBrace X) : g.toPerm = g.toPermGroup.val := rfl

/-- Extensionality via underlying permutations. -/
theorem ext_toPerm {g h : PermGroupBrace X} (hgh : g.toPerm = h.toPerm) : g = h :=
  ext (Subtype.ext hgh)

/-- Multiplicative group structure on `PermGroupBrace X` given by composition in `permGroup X`. -/
instance instGroup : Group (PermGroupBrace X) where
  one := ofPermGroup 1
  mul g h := ofPermGroup (g.toPermGroup * h.toPermGroup)
  inv g := ofPermGroup g.toPermGroup⁻¹
  div g h := ofPermGroup (g.toPermGroup / h.toPermGroup)
  npow n g := ofPermGroup (g.toPermGroup ^ n)
  zpow n g := ofPermGroup (g.toPermGroup ^ n)
  mul_assoc _ _ _ := ext (mul_assoc _ _ _)
  one_mul _ := ext (one_mul _)
  mul_one _ := ext (mul_one _)
  inv_mul_cancel _ := ext (inv_mul_cancel _)
  div_eq_mul_inv _ _ := ext (div_eq_mul_inv _ _)
  npow_zero _ := ext (pow_zero _)
  npow_succ _ _ := ext (pow_succ _ _)
  zpow_zero' _ := ext (zpow_zero _)
  zpow_succ' _ _ := ext (DivInvMonoid.zpow_succ' _ _)
  zpow_neg' _ _ := ext (DivInvMonoid.zpow_neg' _ _)

/-- `PermGroupBrace.toPerm` of `1`. -/
@[simp]
theorem toPerm_one : (1 : PermGroupBrace X).toPerm = 1 := rfl

/-- `PermGroupBrace.toPerm` of a product. -/
@[simp]
theorem toPerm_mul (g h : PermGroupBrace X) : (g * h).toPerm = g.toPerm * h.toPerm := rfl

/-- `PermGroupBrace.toPerm` of an inverse. -/
@[simp]
theorem toPerm_inv (g : PermGroupBrace X) : g⁻¹.toPerm = g.toPerm⁻¹ := rfl

/-- `Finite` instance on `PermGroupBrace X` when `X` is finite. -/
instance instFinite [Finite X] : Finite (PermGroupBrace X) :=
  Finite.of_equiv (permGroup X) ⟨ofPermGroup, toPermGroup, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical multiplicative group isomorphism between `PermGroupBrace X` and `permGroup X`. -/
def mulEquiv : PermGroupBrace X ≃* permGroup X where
  toFun := toPermGroup
  invFun := ofPermGroup
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The generator $\sigma_x \in \mathcal{G}(X)$. -/
@[expose]
def ofSigma (x : X) : PermGroupBrace X :=
  ofPermGroup ⟨sigma x, sigma_mem_permGroup x⟩

/-- Definitional equality for `PermGroupBrace.ofSigma`. -/
theorem ofSigma_def (x : X) : ofSigma x = ofPermGroup ⟨sigma x, sigma_mem_permGroup x⟩ := rfl

/-- Underlying permutation of `ofSigma x`. -/
@[simp]
theorem toPerm_ofSigma (x : X) : (ofSigma x).toPerm = sigma x := rfl

/-- The generator $\sigma_x^{-1} = \lambda_x \in \mathcal{G}(X)$. -/
@[expose]
def ofSigmaInv (x : X) : PermGroupBrace X := (ofSigma x)⁻¹

/-- Definitional equality for `PermGroupBrace.ofSigmaInv`. -/
theorem ofSigmaInv_def (x : X) : ofSigmaInv x = (ofSigma x)⁻¹ := rfl

/-- Underlying permutation of `ofSigmaInv x`. -/
@[simp]
theorem toPerm_ofSigmaInv (x : X) : (ofSigmaInv x).toPerm = (sigma x).symm := rfl

/-- Multiplicative inverse of `ofSigmaInv x` is `ofSigma x`. -/
@[simp]
theorem inv_ofSigmaInv (x : X) : (ofSigmaInv x)⁻¹ = ofSigma x :=
  inv_inv (ofSigma x)

private noncomputable def structureToPermGroupMulHom [IsNondegenerate X] :
    StructureBrace X →* PermGroupBrace X where
  toFun a := ofPermGroup ⟨StructureBrace.toPerm a, by
    rw [← StructureBrace.range_toPerm]
    exact ⟨a, rfl⟩⟩
  map_one' := ext_toPerm (map_one StructureBrace.toPerm)
  map_mul' a b := ext_toPerm (map_mul StructureBrace.toPerm a b)

private lemma ker_structureToPermGroupMulHom [IsNondegenerate X] :
    (structureToPermGroupMulHom (X := X)).ker = LeftBrace.socle (StructureBrace X) := by
  ext a
  rw [MonoidHom.mem_ker, StructureBrace.mem_socle_iff]
  constructor
  · intro h
    exact congrArg toPerm h
  · intro h
    exact ext_toPerm h

private lemma surjective_structureToPermGroupMulHom [IsNondegenerate X] :
    Function.Surjective (structureToPermGroupMulHom (X := X)) := by
  rintro ⟨⟨f, hf⟩⟩
  rw [← StructureBrace.range_toPerm] at hf
  rcases hf with ⟨a, rfl⟩
  exact ⟨a, rfl⟩

/-- Canonical multiplicative group isomorphism
$G(X) / \mathrm{Soc}(G(X)) \xrightarrow{\sim} \mathcal{G}(X)$. -/
noncomputable def quotientSocleMulEquiv [IsNondegenerate X] :
    (StructureBrace X ⧸ LeftBrace.IsLeftIdeal.toAddSubgroup
      (LeftBrace.socle (StructureBrace X))) ≃* PermGroupBrace X := by
  let q := LeftBrace.Quotient.mk (LeftBrace.socle (StructureBrace X))
  have hker : ∀ a b : StructureBrace X,
      q a = q b ↔ structureToPermGroupMulHom a = structureToPermGroupMulHom b := by
    intro a b
    have h1 : q a = q b ↔ a⁻¹ * b ∈ LeftBrace.socle (StructureBrace X) := by
      rw [← inv_mul_eq_one, ← map_inv, ← map_mul, LeftBrace.Quotient.mk_eq_one_iff]
    have h2 : structureToPermGroupMulHom a = structureToPermGroupMulHom b ↔
        a⁻¹ * b ∈ (structureToPermGroupMulHom (X := X)).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
    rw [h1, h2, ker_structureToPermGroupMulHom]
  have hsurj := LeftBrace.Quotient.mk_surjective (LeftBrace.socle (StructureBrace X))
  let toFun : (StructureBrace X ⧸ LeftBrace.IsLeftIdeal.toAddSubgroup
      (LeftBrace.socle (StructureBrace X))) → PermGroupBrace X :=
    fun c ↦ structureToPermGroupMulHom (hsurj c).choose
  have htoFun : ∀ a : StructureBrace X, toFun (q a) = structureToPermGroupMulHom a :=
    fun a ↦ (hker _ _).mp (hsurj (q a)).choose_spec
  have hbij : Function.Bijective toFun := by
    constructor
    · intro c₁ c₂ hc
      rcases hsurj c₁ with ⟨a, rfl⟩
      rcases hsurj c₂ with ⟨b, rfl⟩
      rw [htoFun, htoFun] at hc
      exact (hker a b).mpr hc
    · intro g
      rcases surjective_structureToPermGroupMulHom g with ⟨a, rfl⟩
      exact ⟨q a, htoFun a⟩
  let hom : (StructureBrace X ⧸ LeftBrace.IsLeftIdeal.toAddSubgroup
      (LeftBrace.socle (StructureBrace X))) →* PermGroupBrace X :=
    { toFun := toFun
      map_one' := by
        rw [← map_one q, htoFun, map_one]
      map_mul' := fun c₁ c₂ ↦ by
        rcases hsurj c₁ with ⟨a, rfl⟩
        rcases hsurj c₂ with ⟨b, rfl⟩
        rw [← map_mul q, htoFun, htoFun, htoFun, map_mul] }
  exact MulEquiv.ofBijective hom hbij

private lemma quotientSocleMulEquiv_mk [IsNondegenerate X] (a : StructureBrace X) :
    quotientSocleMulEquiv (LeftBrace.Quotient.mk (LeftBrace.socle (StructureBrace X)) a) =
      structureToPermGroupMulHom a := by
  let q := LeftBrace.Quotient.mk (LeftBrace.socle (StructureBrace X))
  have hmem_ker : ∀ b : StructureBrace X, q b = q a →
      structureToPermGroupMulHom b = structureToPermGroupMulHom a := by
    intro b hq
    have hmem : b⁻¹ * a ∈ LeftBrace.socle (StructureBrace X) := by
      rw [← LeftBrace.Quotient.mk_eq_one_iff, map_mul, map_inv, hq, inv_mul_cancel]
    have hmem' : b⁻¹ * a ∈ (structureToPermGroupMulHom (X := X)).ker := by
      rwa [ker_structureToPermGroupMulHom]
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hmem'
    exact hmem'
  exact hmem_ker _
    (LeftBrace.Quotient.mk_surjective (LeftBrace.socle (StructureBrace X)) (q a)).choose_spec

/-- Canonical additive commutative group structure on `PermGroupBrace X` transported from
$G(X) / \mathrm{Soc}(G(X))$. -/
noncomputable instance instAddCommGroup [IsNondegenerate X] :
    AddCommGroup (PermGroupBrace X) :=
  (quotientSocleMulEquiv (X := X)).symm.toEquiv.addCommGroup

/-- Canonical `LeftBrace` structure on `PermGroupBrace X` whose multiplicative group is
`instGroup` (composition in `permGroup X`) and whose additive group is transported from
$G(X) / \mathrm{Soc}(G(X))$. -/
noncomputable instance instLeftBrace [IsNondegenerate X] : LeftBrace (PermGroupBrace X) where
  toAddCommGroup := instAddCommGroup
  toGroup := instGroup
  mul_add_add_self a b c := by
    let e := quotientSocleMulEquiv (X := X)
    have hadd : ∀ u v : PermGroupBrace X, e.symm (u + v) = e.symm u + e.symm v := fun u v ↦ by
      change e.symm (e (e.symm u + e.symm v)) = e.symm u + e.symm v
      exact e.symm_apply_apply _
    apply e.symm.injective
    rw [hadd, hadd, map_mul, map_mul, map_mul, hadd]
    exact LeftBrace.mul_add_add_self (e.symm a) (e.symm b) (e.symm c)

/-- The canonical left brace isomorphism
$G(X) / \mathrm{Soc}(G(X)) \xrightarrow{\sim} \mathcal{G}(X)$. -/
noncomputable def quotientSocleEquiv [IsNondegenerate X] :
    LeftBraceEquiv
      (StructureBrace X ⧸ LeftBrace.IsLeftIdeal.toAddSubgroup
        (LeftBrace.socle (StructureBrace X)))
      (PermGroupBrace X) where
  toEquiv := (quotientSocleMulEquiv (X := X)).toEquiv
  map_add' c₁ c₂ := by
    let e := quotientSocleMulEquiv (X := X)
    apply e.symm.injective
    change e.symm (e (c₁ + c₂)) = e.symm (e (e.symm (e c₁) + e.symm (e c₂)))
    simp
  map_mul' := (quotientSocleMulEquiv (X := X)).map_mul'

/-- The canonical surjective left brace homomorphism $G(X) \to \mathcal{G}(X)$. -/
noncomputable def structureToPermGroupBrace [IsNondegenerate X] :
    LeftBraceHom (StructureBrace X) (PermGroupBrace X) :=
  quotientSocleEquiv.toLeftBraceHom.comp
    (LeftBrace.Quotient.mk (LeftBrace.socle (StructureBrace X)))

/-- `structureToPermGroupBrace` maps $a \in G(X)$ to its underlying permutation `toPerm a`. -/
@[simp]
theorem toPerm_structureToPermGroupBrace [IsNondegenerate X] (a : StructureBrace X) :
    (structureToPermGroupBrace a).toPerm = StructureBrace.toPerm a := by
  change (quotientSocleMulEquiv (LeftBrace.Quotient.mk _ a)).toPerm = _
  rw [quotientSocleMulEquiv_mk]
  rfl

/-- `structureToPermGroupBrace` sends each generator `single x` to `ofSigmaInv x`. -/
@[simp]
theorem structureToPermGroupBrace_single [IsNondegenerate X] (x : X) :
    structureToPermGroupBrace (StructureBrace.single x) = ofSigmaInv x := by
  apply ext_toPerm
  rw [toPerm_structureToPermGroupBrace, StructureBrace.toPerm_single, toPerm_ofSigmaInv]

/-- `structureToPermGroupBrace` is surjective. -/
theorem structureToPermGroupBrace_surjective [IsNondegenerate X] :
    Function.Surjective (structureToPermGroupBrace (X := X)) :=
  quotientSocleEquiv.surjective.comp
    (LeftBrace.Quotient.mk_surjective (LeftBrace.socle (StructureBrace X)))

/-- Action of `LeftBrace.lambda` in `PermGroupBrace X` on generators `ofSigmaInv y`:
$\lambda_g(\sigma_y^{-1}) = \sigma_{g(y)}^{-1}$. -/
@[simp]
theorem lambda_ofSigmaInv [IsNondegenerate X] (g : PermGroupBrace X) (y : X) :
    LeftBrace.lambda g (ofSigmaInv y) = ofSigmaInv (g.toPerm y) := by
  rcases structureToPermGroupBrace_surjective g with ⟨a, rfl⟩
  rw [← structureToPermGroupBrace_single y, ← LeftBraceHom.map_lambda,
    StructureBrace.lambda_apply_single, structureToPermGroupBrace_single,
    toPerm_structureToPermGroupBrace]

/-- The elements $\{\sigma_x^{-1} \mid x \in X\}$ generate the additive group
$(\mathcal{G}(X), +)$. -/
theorem addSubgroup_closure_range_ofSigmaInv [IsNondegenerate X] :
    AddSubgroup.closure (Set.range (ofSigmaInv (X := X))) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rcases structureToPermGroupBrace_surjective g with ⟨a, rfl⟩
  have ha : a ∈ AddSubgroup.closure (Set.range (StructureBrace.single (X := X))) := by
    rw [StructureBrace.addSubgroup_closure_range_single]
    exact True.intro
  have hmap : AddSubgroup.map structureToPermGroupBrace.toAddMonoidHom
      (AddSubgroup.closure (Set.range (StructureBrace.single (X := X)))) ≤
      AddSubgroup.closure (Set.range (ofSigmaInv (X := X))) := by
    rw [AddSubgroup.map_le_iff_le_comap, AddSubgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    exact AddSubgroup.subset_closure
      (show structureToPermGroupBrace (StructureBrace.single x) ∈
          Set.range (ofSigmaInv (X := X)) from ⟨x, (structureToPermGroupBrace_single x).symm⟩)
  exact hmap ⟨a, ha, rfl⟩

/-- In `PermGroupBrace X`, $\sigma_x = -\sigma_{x \cdot x}^{-1}$ for every $x \in X$. -/
theorem ofSigma_eq_neg_ofSigmaInv_sq [IsNondegenerate X] (x : X) :
    ofSigma x = -ofSigmaInv (sigma x x) := by
  have h := LeftBrace.sqMap_eq_neg_inv (ofSigmaInv x)
  rw [YangBaxter.CycleSet.sqMap_apply, LeftBrace.sigma_apply, inv_ofSigmaInv,
    lambda_ofSigmaInv, toPerm_ofSigma] at h
  exact (neg_eq_iff_eq_neg.mp h.symm)

/-- The difference sets $\{\sigma_x - \sigma_y \mid x, y \in X\}$ and
$\{\sigma_x^{-1} - \sigma_y^{-1} \mid x, y \in X\}$ coincide in `PermGroupBrace X`. -/
theorem range_sub_ofSigma_eq_range_sub_ofSigmaInv [IsNondegenerate X] :
    {g : PermGroupBrace X | ∃ x y : X, g = ofSigma x - ofSigma y} =
      {g : PermGroupBrace X | ∃ x y : X, g = ofSigmaInv x - ofSigmaInv y} := by
  ext g
  constructor
  · rintro ⟨x, y, rfl⟩
    refine ⟨sigma y y, sigma x x, ?_⟩
    rw [ofSigma_eq_neg_ofSigmaInv_sq x, ofSigma_eq_neg_ofSigmaInv_sq y]
    abel
  · rintro ⟨x, y, rfl⟩
    rcases (IsNondegenerate.bijective_sqMap (X := X)).surjective x with ⟨x', hx'⟩
    rcases (IsNondegenerate.bijective_sqMap (X := X)).surjective y with ⟨y', hy'⟩
    refine ⟨y', x', ?_⟩
    rw [ofSigma_eq_neg_ofSigmaInv_sq y', ofSigma_eq_neg_ofSigmaInv_sq x']
    rw [sqMap_apply] at hx' hy'
    rw [hx', hy']
    abel

/-- If $X$ is an irretractable non-degenerate cycle set, then the socle of its associated
permutation group left brace $\mathcal{G}(X)$ is trivial. -/
theorem socle_eq_bot_of_isIrretractable [IsNondegenerate X]
    (hirr : PaperLib.YangBaxter.CycleSet.IsIrretractable X) :
    LeftBrace.socle (PermGroupBrace X) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  apply ext_toPerm
  ext y
  rw [LeftBrace.mem_socle_iff_lambda_apply] at hg
  have hy := hg (ofSigmaInv y)
  rw [lambda_ofSigmaInv] at hy
  have hperm := congrArg (fun u : PermGroupBrace X ↦ u.toPerm⁻¹) hy
  have hinv : ∀ z : X, (ofSigmaInv z).toPerm⁻¹ = sigma z := fun z ↦ by
    rw [toPerm_ofSigmaInv]
    exact Equiv.symm_symm (sigma z)
  rw [hinv, hinv] at hperm
  exact hirr hperm

end PermGroupBrace

end YangBaxter.CycleSet

/-! ### Isomorphism $A / \mathrm{Soc}(A) \cong \mathcal{G}(A)$ -/

namespace LeftBrace

section QuotientSocleEquiv

variable (A : Type*) [LeftBrace A]

private def quotientSocleLift : LeftBraceHom (YangBaxter.CycleSet.StructureBrace A) A :=
  YangBaxter.CycleSet.StructureBrace.liftToLeftBrace (YangBaxter.CycleSetHom.id A)

private lemma quotientSocleLift_single (a : A) :
    quotientSocleLift A (YangBaxter.CycleSet.StructureBrace.single a) = a :=
  YangBaxter.CycleSet.StructureBrace.liftToLeftBrace_single (YangBaxter.CycleSetHom.id A) a

private lemma toPerm_eq_lambda_quotientSocleLift (u : YangBaxter.CycleSet.StructureBrace A) :
    YangBaxter.CycleSet.StructureBrace.toPerm u =
      (lambdaAddEquiv (quotientSocleLift A u)).toEquiv := by
  ext b
  have h1 := congrArg (quotientSocleLift A)
    (YangBaxter.CycleSet.StructureBrace.lambda_apply_single u b)
  rw [LeftBraceHom.map_lambda, quotientSocleLift_single, quotientSocleLift_single] at h1
  exact h1.symm

private lemma surjective_comp_quotientSocleLift :
    Function.Surjective ((Quotient.mk (socle A)).comp (quotientSocleLift A)) := by
  intro c
  rcases Quotient.mk_surjective (socle A) c with ⟨a, rfl⟩
  refine ⟨YangBaxter.CycleSet.StructureBrace.single a, ?_⟩
  change Quotient.mk (socle A) (quotientSocleLift A (YangBaxter.CycleSet.StructureBrace.single a)) =
    Quotient.mk (socle A) a
  rw [quotientSocleLift_single]

/-- For any left brace $A$, the quotient left brace $A / \mathrm{Soc}(A)$ is isomorphic as a left
brace to the associated permutation group left brace $\mathcal{G}(A)$ of the cycle set
$(A, \cdot)$. -/
noncomputable def quotientSocleEquivPermGroupBrace :
    LeftBraceEquiv (A ⧸ IsLeftIdeal.toAddSubgroup (socle A))
      (YangBaxter.CycleSet.PermGroupBrace A) := by
  let qA := Quotient.mk (socle A)
  let ψ : LeftBraceHom (YangBaxter.CycleSet.StructureBrace A)
      (A ⧸ IsLeftIdeal.toAddSubgroup (socle A)) := qA.comp (quotientSocleLift A)
  let φ : LeftBraceHom (YangBaxter.CycleSet.StructureBrace A)
      (YangBaxter.CycleSet.PermGroupBrace A) :=
    YangBaxter.CycleSet.PermGroupBrace.structureToPermGroupBrace
  have hker : ∀ u : YangBaxter.CycleSet.StructureBrace A, ψ u = 0 ↔ φ u = 0 := by
    intro u
    change qA (quotientSocleLift A u) = 0 ↔ φ u = 0
    rw [Quotient.mk_eq_zero_iff, mem_socle_iff_lambda_apply]
    constructor
    · intro h
      rw [← LeftBrace.one_eq_zero]
      apply YangBaxter.CycleSet.PermGroupBrace.ext_toPerm
      rw [YangBaxter.CycleSet.PermGroupBrace.toPerm_structureToPermGroupBrace,
        YangBaxter.CycleSet.PermGroupBrace.toPerm_one, toPerm_eq_lambda_quotientSocleLift A u]
      ext b
      exact h b
    · intro h b
      rw [← LeftBrace.one_eq_zero] at h
      have h1 := congrArg YangBaxter.CycleSet.PermGroupBrace.toPerm h
      rw [YangBaxter.CycleSet.PermGroupBrace.toPerm_structureToPermGroupBrace,
        YangBaxter.CycleSet.PermGroupBrace.toPerm_one, toPerm_eq_lambda_quotientSocleLift A u] at h1
      exact Equiv.congr_fun h1 b
  have hsurj_ψ : Function.Surjective ψ := surjective_comp_quotientSocleLift A
  have hsame : ∀ u v : YangBaxter.CycleSet.StructureBrace A, ψ u = ψ v ↔ φ u = φ v := by
    intro u v
    rw [← sub_eq_zero, ← map_sub ψ, hker (u - v), map_sub φ, sub_eq_zero]
  let toFun : (A ⧸ IsLeftIdeal.toAddSubgroup (socle A)) → YangBaxter.CycleSet.PermGroupBrace A :=
    fun c ↦ φ (hsurj_ψ c).choose
  have htoFun : ∀ u : YangBaxter.CycleSet.StructureBrace A, toFun (ψ u) = φ u :=
    fun u ↦ (hsame _ _).mp (hsurj_ψ (ψ u)).choose_spec
  have hbij : Function.Bijective toFun := by
    constructor
    · intro c₁ c₂ h
      rcases hsurj_ψ c₁ with ⟨u, rfl⟩
      rcases hsurj_ψ c₂ with ⟨v, rfl⟩
      rw [htoFun, htoFun] at h
      exact (hsame u v).mpr h
    · intro g
      rcases YangBaxter.CycleSet.PermGroupBrace.structureToPermGroupBrace_surjective g with
        ⟨u, rfl⟩
      exact ⟨ψ u, htoFun u⟩
  exact
    { toEquiv := Equiv.ofBijective toFun hbij
      map_add' := fun c₁ c₂ ↦ by
        rcases hsurj_ψ c₁ with ⟨u, rfl⟩
        rcases hsurj_ψ c₂ with ⟨v, rfl⟩
        change toFun (ψ u + ψ v) = toFun (ψ u) + toFun (ψ v)
        rw [← map_add ψ, htoFun, htoFun, htoFun, map_add φ]
      map_mul' := fun c₁ c₂ ↦ by
        rcases hsurj_ψ c₁ with ⟨u, rfl⟩
        rcases hsurj_ψ c₂ with ⟨v, rfl⟩
        change toFun (ψ u * ψ v) = toFun (ψ u) * toFun (ψ v)
        rw [← map_mul ψ, htoFun, htoFun, htoFun, map_mul φ] }

/-- Evaluation of `quotientSocleEquivPermGroupBrace` on a coset `Quotient.mk (socle A) a`. -/
@[simp]
theorem quotientSocleEquivPermGroupBrace_mk (a : A) :
    quotientSocleEquivPermGroupBrace A (Quotient.mk (socle A) a) =
      YangBaxter.CycleSet.PermGroupBrace.ofSigmaInv a := by
  let ψ : LeftBraceHom (YangBaxter.CycleSet.StructureBrace A)
      (A ⧸ IsLeftIdeal.toAddSubgroup (socle A)) :=
    (Quotient.mk (socle A)).comp (quotientSocleLift A)
  have hker_eq : ∀ u : YangBaxter.CycleSet.StructureBrace A,
      ψ u = Quotient.mk (socle A) a →
        (YangBaxter.CycleSet.PermGroupBrace.structureToPermGroupBrace u).toPerm =
          (YangBaxter.CycleSet.PermGroupBrace.ofSigmaInv a).toPerm := by
    intro u hu
    rw [YangBaxter.CycleSet.PermGroupBrace.toPerm_structureToPermGroupBrace,
      YangBaxter.CycleSet.PermGroupBrace.toPerm_ofSigmaInv, toPerm_eq_lambda_quotientSocleLift A u]
    have hdiff : quotientSocleLift A u - a ∈ socle A := by
      rw [← Quotient.mk_eq_zero_iff, map_sub, sub_eq_zero]
      exact hu
    have hlam_eq : lambda (quotientSocleLift A u) = lambda a := by
      have h1 : a⁻¹ * quotientSocleLift A u ∈ socle A := by
        rw [inv_mul_mem_iff_neg_add_mem, neg_add_eq_sub]
        exact hdiff
      rw [mem_socle_iff_lambda_eq_one, map_mul, map_inv, inv_mul_eq_one] at h1
      exact h1.symm
    ext b
    change lambda (quotientSocleLift A u) b = (YangBaxter.CycleSet.sigma a).symm b
    rw [hlam_eq, LeftBrace.sigma_symm_apply]
  apply YangBaxter.CycleSet.PermGroupBrace.ext_toPerm
  exact hker_eq _ (surjective_comp_quotientSocleLift A (Quotient.mk (socle A) a)).choose_spec

end QuotientSocleEquiv

/-- The associated permutation group left brace of `ZMod4LeftBrace` is nontrivial. -/
theorem nontrivial_permGroupBrace_zmod4 :
    Nontrivial (YangBaxter.CycleSet.PermGroupBrace ZMod4LeftBrace) :=
  (quotientSocleEquivPermGroupBrace ZMod4LeftBrace).toEquiv.nontrivial_congr.mp
    ZMod4LeftBrace.nontrivial_quotient_socle

end LeftBrace
