module

public import PaperLib.Algebra.LeftBrace.CycleSetBridge
public import PaperLib.Algebra.YangBaxter.LeftQuasigroup
public import PaperLib.Algebra.YangBaxter.SkewBrace

/-!
# Derived Solutions and Drinfel'd Equivalences of Yang--Baxter Solutions

This module formalizes **Drinfel'd homomorphisms**, **Drinfel'd equivalences**, and Soloviev's
**derived solution** attached to a left non-degenerate set-theoretic solution of the Yang--Baxter
(braid) equation, following Soloviev and Doikou--Rybolowicz--Stefanelli, under standard Lean
axioms.

## Main declarations

- `YangBaxter.IsDrinfeldHom`, `YangBaxter.DrinfeldEquiv`, `YangBaxter.SolEquiv.toDrinfeldEquiv`:
  Drinfel'd homomorphisms, Drinfel'd equivalences, and functoriality from `SolEquiv`.
- `YangBaxter.derivedOp`, `YangBaxter.derivedSol`, `YangBaxter.derivedDrinfeldPerm`,
  `YangBaxter.derivedDrinfeldEquiv`, `Function.Bijective.derivedSol`: Soloviev's derived map
  $r'(a, b) = (\lambda_a(\rho_{\lambda_b^{-1}(a)}(b)), a)$ and shear equivalence
  $\Phi_r(a, b) = (\lambda_a(b), a)$.
- `YangBaxter.IsYBESolution.derivedSol`, `YangBaxter.IsYBESolution.derivedOp_left_distrib`:
  Soloviev's theorem and left self-distributivity of the derived operation.
- `YangBaxter.derivedSol_eq_swap_of_involutive`, `YangBaxter.involutiveDrinfeldEquivSwap`,
  `SkewLeftBrace.toBraidSolution_eq_toYBE`, `LeftBrace.isInvolutiveYBESolution_toBraidSolution`,
  `LeftBrace.derivedSol_toBraidSolution_eq_swap`,
  `ZMod4LeftBrace.nonempty_drinfeldEquiv_swap_and_isEmpty_solEquiv`: involutive collapse, Rump
  left brace bridges, and strictness of Drinfel'd equivalence over `SolEquiv`.

## References

* Li Guo, Yan Jiang, Yunhe Sheng, You Wang, *Rota-Baxter operators on braces, post-braces and
  the Yang-Baxter equation*, arXiv:2512.16116 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace YangBaxter
section LeftNondegenerateBridges
variable {X : Type*} {r : X × X → X × X}

/-- Every left-right non-degenerate map $r : X \times X \to X \times X$ is left non-degenerate. -/
theorem IsLeftRightNondegenerate.isLeftNondegenerate (h : IsLeftRightNondegenerate r) :
    IsLeftNondegenerate r :=
  ((isLeftRightNondegenerate_iff_left_and_right r).mp h).1

/-- Every non-degenerate set-theoretic Yang--Baxter solution is left non-degenerate. -/
theorem IsNondegenerateYBESolution.isLeftNondegenerate (h : IsNondegenerateYBESolution r) :
    IsLeftNondegenerate r :=
  ((isNondegenerateYBESolution_iff_and r).mp h).2.isLeftNondegenerate

end LeftNondegenerateBridges

section DrinfeldMorphisms
variable {X Y Z : Type*}

/-- A Drinfel'd homomorphism between set-theoretic maps $(X, r)$ and $(Y, r')$ is a map
$\omega : X \times X \to Y \times Y$ satisfying $\omega \circ r = r' \circ \omega$. -/
def IsDrinfeldHom (r : X × X → X × X) (r' : Y × Y → Y × Y) (ω : X × X → Y × Y) : Prop :=
  ω ∘ r = r' ∘ ω

theorem isDrinfeldHom_def (r : X × X → X × X) (r' : Y × Y → Y × Y) (ω : X × X → Y × Y) :
    IsDrinfeldHom r r' ω = (ω ∘ r = r' ∘ ω) := by rfl

@[simp, grind =] theorem isDrinfeldHom_iff (r : X × X → X × X) (r' : Y × Y → Y × Y)
    (ω : X × X → Y × Y) : IsDrinfeldHom r r' ω ↔ ω ∘ r = r' ∘ ω := by rfl

/-- Pointwise characterization of `YangBaxter.IsDrinfeldHom` on pairs in $X \times X$. -/
theorem isDrinfeldHom_iff_forall (r : X × X → X × X) (r' : Y × Y → Y × Y) (ω : X × X → Y × Y) :
    IsDrinfeldHom r r' ω ↔ ∀ p : X × X, ω (r p) = r' (ω p) := by
  rw [isDrinfeldHom_iff]; exact ⟨fun h p ↦ congr_fun h p, fun h ↦ funext h⟩

/-- The identity map on $X \times X$ is a Drinfel'd homomorphism from $r$ to $r$. -/
theorem isDrinfeldHom_id (r : X × X → X × X) : IsDrinfeldHom r r id := by
  rw [isDrinfeldHom_iff]; rfl

/-- Composition of Drinfel'd homomorphisms. -/
theorem IsDrinfeldHom.comp {r : X × X → X × X} {r' : Y × Y → Y × Y} {r'' : Z × Z → Z × Z}
    {ω : X × X → Y × Y} {ω' : Y × Y → Z × Z} (hω' : IsDrinfeldHom r' r'' ω')
    (hω : IsDrinfeldHom r r' ω) : IsDrinfeldHom r r'' (ω' ∘ ω) :=
  (isDrinfeldHom_iff_forall r r'' (ω' ∘ ω)).mpr fun p ↦ by
    simp only [Function.comp_apply]
    rw [(isDrinfeldHom_iff_forall r r' ω).mp hω p, (isDrinfeldHom_iff_forall r' r'' ω').mp hω' _]

/-- Every homomorphism $f : (X, r) \to (Y, r')$ of set-theoretic maps induces a Drinfel'd
homomorphism $f \times f : X \times X \to Y \times Y$. -/
theorem IsSolHom.isDrinfeldHom {r : X × X → X × X} {r' : Y × Y → Y × Y} {f : X → Y}
    (hf : IsSolHom r r' f) : IsDrinfeldHom r r' (Prod.map f f) :=
  (isDrinfeldHom_iff_forall r r' (Prod.map f f)).mpr fun ⟨x, y⟩ ↦
    ((isSolHom_iff r r' f).mp hf x y).symm

/-- A Drinfel'd isomorphism (equivalence) between $(X, r)$ and $(Y, r')$ is a bijection
$\omega : X \times X \simeq Y \times Y$ intertwining $r$ and $r'$. -/
structure DrinfeldEquiv (r : X × X → X × X) (r' : Y × Y → Y × Y) extends
    (X × X) ≃ (Y × Y) where
  /-- Intertwining relation $\omega(r(p)) = r'(\omega(p))$ for all $p \in X \times X$. -/
  map_sol' : ∀ p : X × X, toFun (r p) = r' (toFun p)

namespace DrinfeldEquiv
variable {r : X × X → X × X} {r' : Y × Y → Y × Y} {r'' : Z × Z → Z × Z}

/-- `EquivLike` instance for `YangBaxter.DrinfeldEquiv`. -/
instance instEquivLike : EquivLike (DrinfeldEquiv r r') (X × X) (Y × Y) where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk f₁ _ =>
      cases e₂ with | mk f₂ _ => congr; exact Equiv.ext (congr_fun h₁)

@[ext] theorem ext {e₁ e₂ : DrinfeldEquiv r r'} (h : ∀ p : X × X, e₁ p = e₂ p) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem coe_toEquiv (e : DrinfeldEquiv r r') (p : X × X) :
    e.toEquiv p = e p := by rfl

@[simp] theorem map_sol (e : DrinfeldEquiv r r') (p : X × X) : e (r p) = r' (e p) := e.map_sol' p

/-- Every Drinfel'd equivalence is a Drinfel'd homomorphism. -/
theorem isDrinfeldHom (e : DrinfeldEquiv r r') : IsDrinfeldHom r r' e :=
  (isDrinfeldHom_iff_forall r r' e).mpr e.map_sol

/-- Identity Drinfel'd equivalence on $(X, r)$. -/
def refl (r : X × X → X × X) : DrinfeldEquiv r r := ⟨Equiv.refl (X × X), fun _ ↦ rfl⟩

theorem refl_def (r : X × X → X × X) : refl r = ⟨Equiv.refl (X × X), fun _ ↦ rfl⟩ := by rfl

@[simp, grind =] theorem refl_apply (r : X × X → X × X) (p : X × X) : refl r p = p := by rfl

/-- Inverse Drinfel'd equivalence from $(Y, r')$ to $(X, r)$. -/
def symm (e : DrinfeldEquiv r r') : DrinfeldEquiv r' r where
  toEquiv := e.toEquiv.symm
  map_sol' q := e.toEquiv.injective <|
    (e.right_inv (r' q)).trans
      ((congr_arg r' (e.right_inv q)).symm.trans (e.map_sol' (e.invFun q)).symm)

@[simp, grind =] theorem symm_toEquiv (e : DrinfeldEquiv r r') :
    e.symm.toEquiv = e.toEquiv.symm := by rfl

@[simp, grind =] theorem apply_symm_apply (e : DrinfeldEquiv r r') (q : Y × Y) :
    e (e.symm q) = q := e.right_inv q

@[simp, grind =] theorem symm_apply_apply (e : DrinfeldEquiv r r') (p : X × X) :
    e.symm (e p) = p := e.left_inv p

@[simp, grind =] theorem symm_symm (e : DrinfeldEquiv r r') : e.symm.symm = e :=
  ext fun _ ↦ by rfl

/-- Composition of Drinfel'd equivalences. -/
def trans (e₁ : DrinfeldEquiv r r') (e₂ : DrinfeldEquiv r' r'') : DrinfeldEquiv r r'' where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_sol' p := (e₂.map_sol' (e₁.toFun p)) ▸ congr_arg e₂.toFun (e₁.map_sol' p)

theorem trans_def (e₁ : DrinfeldEquiv r r') (e₂ : DrinfeldEquiv r' r'') :
    (e₁.trans e₂).toEquiv = e₁.toEquiv.trans e₂.toEquiv := by rfl

@[simp, grind =] theorem trans_apply (e₁ : DrinfeldEquiv r r') (e₂ : DrinfeldEquiv r' r'')
    (p : X × X) : e₁.trans e₂ p = e₂ (e₁ p) := by rfl

private theorem bijective_mp (e : DrinfeldEquiv r r') (hr : Function.Bijective r) :
    Function.Bijective r' := by
  have hcomp : r' = e ∘ r ∘ e.symm := funext fun q ↦ by
    simp only [Function.comp_apply, e.map_sol, apply_symm_apply]
  rw [hcomp]; exact (EquivLike.bijective e).comp (hr.comp (EquivLike.bijective e.symm))

/-- Bijectivity of $r$ is invariant under Drinfel'd equivalence. -/
theorem bijective_iff (e : DrinfeldEquiv r r') : Function.Bijective r ↔ Function.Bijective r' :=
  ⟨e.bijective_mp, e.symm.bijective_mp⟩

private theorem involutive_mp (e : DrinfeldEquiv r r') (hr : Function.Involutive r) :
    Function.Involutive r' := fun q ↦ by
  calc
    r' (r' q) = r' (r' (e (e.symm q))) :=
      congr_arg (fun z ↦ r' (r' z)) (e.apply_symm_apply q).symm
    _ = r' (e (r (e.symm q))) := congr_arg r' (e.map_sol (e.symm q)).symm
    _ = e (r (r (e.symm q))) := (e.map_sol (r (e.symm q))).symm
    _ = e (e.symm q) := congr_arg e (hr (e.symm q))
    _ = q := e.apply_symm_apply q

/-- Involutivity of $r$ is invariant under Drinfel'd equivalence. -/
theorem involutive_iff (e : DrinfeldEquiv r r') :
    Function.Involutive r ↔ Function.Involutive r' :=
  ⟨e.involutive_mp, e.symm.involutive_mp⟩

end DrinfeldEquiv

/-- Every isomorphism $e : (X, r) \simeq (Y, r')$ of set-theoretic maps induces a Drinfel'd
equivalence $e \times e : (X \times X, r) \simeq (Y \times Y, r')$. -/
def SolEquiv.toDrinfeldEquiv {r : X × X → X × X} {r' : Y × Y → Y × Y} (e : SolEquiv r r') :
    DrinfeldEquiv r r' where
  toEquiv := Equiv.prodCongr e.toEquiv e.toEquiv
  map_sol' p := (e.map_prod p).symm

theorem SolEquiv.toDrinfeldEquiv_def {r : X × X → X × X} {r' : Y × Y → Y × Y}
    (e : SolEquiv r r') :
    e.toDrinfeldEquiv =
      ⟨Equiv.prodCongr e.toEquiv e.toEquiv, fun p ↦ (e.map_prod p).symm⟩ := by rfl

@[simp, grind =] theorem SolEquiv.toDrinfeldEquiv_apply {r : X × X → X × X}
    {r' : Y × Y → Y × Y} (e : SolEquiv r r') (p : X × X) :
    e.toDrinfeldEquiv p = Prod.map e e p := by rfl

/-- A map $r : X \times X \to X \times X$ is isomorphic via `SolEquiv` to the coordinate twist
`Prod.swap` on $X$ if and only if $r = \mathrm{swap}$. -/
theorem nonempty_solEquiv_swap_iff (r : X × X → X × X) :
    Nonempty (SolEquiv r (Prod.swap : X × X → X × X)) ↔ r = Prod.swap := by
  refine ⟨fun ⟨e⟩ ↦ funext fun ⟨x, y⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hp := e.map_pair x y
    exact Prod.ext
      ((EquivLike.injective e) (congr_arg Prod.fst hp).symm)
      ((EquivLike.injective e) (congr_arg Prod.snd hp).symm)
  · rw [h]; exact ⟨SolEquiv.refl (Prod.swap : X × X → X × X)⟩

end DrinfeldMorphisms

section DerivedSolution
variable {X : Type*} {r : X × X → X × X}

/-- Soloviev's derived binary operation
$a \triangleright_r b := \lambda_a(\rho_{\lambda_b^{-1}(a)}(b))$ associated to a left
non-degenerate set-theoretic map $r : X \times X \to X \times X$. -/
noncomputable def derivedOp (hr : IsLeftNondegenerate r) (a b : X) : X :=
  ybeLeft r a (ybeRight r ((hr.leftPerm b).symm a) b)

theorem derivedOp_def (hr : IsLeftNondegenerate r) :
    derivedOp hr = fun a b ↦ ybeLeft r a (ybeRight r ((hr.leftPerm b).symm a) b) := by rfl

theorem derivedOp_apply (hr : IsLeftNondegenerate r) (a b : X) :
    derivedOp hr a b = ybeLeft r a (ybeRight r ((hr.leftPerm b).symm a) b) := by rfl

/-- Cancellation identity $(\lambda_x(y)) \triangleright_r x = \lambda_{\lambda_x(y)}(\rho_y(x))$
for Soloviev's derived operation. -/
@[grind =] theorem derivedOp_ybeLeft (hr : IsLeftNondegenerate r) (x y : X) :
    derivedOp hr (ybeLeft r x y) x = ybeLeft r (ybeLeft r x y) (ybeRight r y x) := by
  rw [derivedOp_apply, hr.leftPerm_symm_apply_ybeLeft]

/-- Soloviev's derived map $r'(a, b) := (a \triangleright_r b,\, a)$ associated to a left
non-degenerate map $r : X \times X \to X \times X$. -/
noncomputable def derivedSol (hr : IsLeftNondegenerate r) : X × X → X × X :=
  fun p ↦ (derivedOp hr p.1 p.2, p.1)

theorem derivedSol_def (hr : IsLeftNondegenerate r) :
    derivedSol hr = fun p ↦ (derivedOp hr p.1 p.2, p.1) := by rfl

@[simp, grind =] theorem derivedSol_apply (hr : IsLeftNondegenerate r) (a b : X) :
    derivedSol hr (a, b) = (derivedOp hr a b, a) := by rfl

/-- Canonical shear permutation $\Phi_r(a, b) = (\lambda_a(b), a)$ on $X \times X$ with inverse
$(u, v) \mapsto (v, \lambda_v^{-1}(u))$ associated to a left non-degenerate map $r$. -/
noncomputable def derivedDrinfeldPerm (hr : IsLeftNondegenerate r) : Equiv.Perm (X × X) where
  toFun p := (ybeLeft r p.1 p.2, p.1)
  invFun q := (q.2, (hr.leftPerm q.2).symm q.1)
  left_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (hr.leftPerm_symm_apply_ybeLeft a b)
  right_inv := fun ⟨u, v⟩ ↦ Prod.ext (hr.ybeLeft_leftPerm_symm_apply v u) rfl

theorem derivedDrinfeldPerm_def (hr : IsLeftNondegenerate r) :
    derivedDrinfeldPerm hr =
      ⟨fun p ↦ (ybeLeft r p.1 p.2, p.1), fun q ↦ (q.2, (hr.leftPerm q.2).symm q.1),
        fun ⟨a, b⟩ ↦ Prod.ext rfl (hr.leftPerm_symm_apply_ybeLeft a b),
        fun ⟨u, v⟩ ↦ Prod.ext (hr.ybeLeft_leftPerm_symm_apply v u) rfl⟩ := by rfl

@[simp, grind =] theorem derivedDrinfeldPerm_apply (hr : IsLeftNondegenerate r) (a b : X) :
    derivedDrinfeldPerm hr (a, b) = (ybeLeft r a b, a) := by rfl

@[simp, grind =] theorem derivedDrinfeldPerm_symm_apply (hr : IsLeftNondegenerate r) (u v : X) :
    (derivedDrinfeldPerm hr).symm (u, v) = (v, (hr.leftPerm v).symm u) := by rfl

/-- The shear permutation `derivedDrinfeldPerm` intertwines $r$ with `derivedSol`. -/
theorem derivedDrinfeldPerm_apply_sol (hr : IsLeftNondegenerate r) (p : X × X) :
    derivedDrinfeldPerm hr (r p) = derivedSol hr (derivedDrinfeldPerm hr p) := by
  rcases p with ⟨a, b⟩
  rw [ybe_pair_eq r a b, derivedDrinfeldPerm_apply, derivedDrinfeldPerm_apply, derivedSol_apply,
    derivedOp_ybeLeft]

/-- Canonical Drinfel'd equivalence $\Phi_r : (X \times X, r) \simeq (X \times X, r')$ between a
left non-degenerate map $r$ and its derived map `derivedSol`. -/
noncomputable def derivedDrinfeldEquiv (hr : IsLeftNondegenerate r) :
    DrinfeldEquiv r (derivedSol hr) where
  toEquiv := derivedDrinfeldPerm hr
  map_sol' := derivedDrinfeldPerm_apply_sol hr

theorem derivedDrinfeldEquiv_def (hr : IsLeftNondegenerate r) :
    derivedDrinfeldEquiv hr = ⟨derivedDrinfeldPerm hr, derivedDrinfeldPerm_apply_sol hr⟩ := by rfl

@[simp, grind =] theorem derivedDrinfeldEquiv_apply (hr : IsLeftNondegenerate r) (a b : X) :
    derivedDrinfeldEquiv hr (a, b) = (ybeLeft r a b, a) := by rfl

@[simp, grind =] theorem derivedDrinfeldEquiv_symm_apply (hr : IsLeftNondegenerate r) (u v : X) :
    (derivedDrinfeldEquiv hr).symm (u, v) = (v, (hr.leftPerm v).symm u) := by rfl

/-- The derived map `derivedSol` is bijective if and only if $r$ is bijective. -/
theorem bijective_derivedSol_iff (hr : IsLeftNondegenerate r) :
    Function.Bijective (derivedSol hr) ↔ Function.Bijective r :=
  (derivedDrinfeldEquiv hr).bijective_iff.symm

/-- The derived map `derivedSol` is involutive if and only if $r$ is involutive. -/
theorem involutive_derivedSol_iff (hr : IsLeftNondegenerate r) :
    Function.Involutive (derivedSol hr) ↔ Function.Involutive r :=
  (derivedDrinfeldEquiv hr).involutive_iff.symm

private theorem ybeLeft_derivedOp (hybe : IsYBESolution r) (hr : IsLeftNondegenerate r)
    (x u y : X) :
    ybeLeft r x (derivedOp hr u y) = derivedOp hr (ybeLeft r x u) (ybeLeft r x y) := by
  rcases (isYBESolution_iff_ybeLeft_ybeRight r).mp hybe with ⟨h1, h2, -⟩
  let z := (hr.leftPerm y).symm u
  have hz : ybeLeft r y z = u := hr.ybeLeft_leftPerm_symm_apply y u
  have hsymm : (hr.leftPerm (ybeLeft r x y)).symm (ybeLeft r x (ybeLeft r y z)) =
      ybeLeft r (ybeRight r y x) z := by rw [← h1 x y z, hr.leftPerm_symm_apply_ybeLeft]
  rw [← hz]
  calc
    ybeLeft r x (derivedOp hr (ybeLeft r y z) y)
      = ybeLeft r x (ybeLeft r (ybeLeft r y z) (ybeRight r z y)) := by rw [derivedOp_ybeLeft]
    _ = ybeLeft r (ybeLeft r x (ybeLeft r y z))
          (ybeLeft r (ybeRight r (ybeLeft r y z) x) (ybeRight r z y)) :=
        (h1 x (ybeLeft r y z) (ybeRight r z y)).symm
    _ = ybeLeft r (ybeLeft r x (ybeLeft r y z))
          (ybeRight r (ybeLeft r (ybeRight r y x) z) (ybeLeft r x y)) := by rw [← h2 x y z]
    _ = derivedOp hr (ybeLeft r x (ybeLeft r y z)) (ybeLeft r x y) := by
        rw [derivedOp_apply, hsymm]

private def derivedTripleMap (r : X × X → X × X) : X × X × X → X × X × X :=
  fun ⟨x, y, z⟩ ↦ (ybeLeft r x (ybeLeft r y z), ybeLeft r x y, x)

private theorem surjective_derivedTripleMap (hr : IsLeftNondegenerate r) :
    Function.Surjective (derivedTripleMap r) := fun ⟨a, b, c⟩ ↦ by
  let y := (hr.leftPerm c).symm b
  let z := (hr.leftPerm y).symm ((hr.leftPerm c).symm a)
  refine ⟨(c, y, z), ?_⟩; dsimp only [derivedTripleMap]
  rw [hr.ybeLeft_leftPerm_symm_apply y, hr.ybeLeft_leftPerm_symm_apply c,
    hr.ybeLeft_leftPerm_symm_apply c]

private theorem derivedTripleMap_map23 (hybe : IsYBESolution r) (hr : IsLeftNondegenerate r)
    (t : X × X × X) :
    derivedTripleMap r (map23 r t) = map12 (derivedSol hr) (derivedTripleMap r t) := by
  rcases t with ⟨x, y, z⟩; dsimp only [derivedTripleMap]
  rw [map23_apply, map12_apply, derivedSol_apply, ← ybeLeft_apply, ← ybeRight_apply,
    ← derivedOp_ybeLeft hr y z, ybeLeft_derivedOp hybe hr]

private theorem derivedTripleMap_map12 (hybe : IsYBESolution r) (hr : IsLeftNondegenerate r)
    (t : X × X × X) :
    derivedTripleMap r (map12 r t) = map23 (derivedSol hr) (derivedTripleMap r t) := by
  rcases t with ⟨x, y, z⟩
  rcases (isYBESolution_iff_ybeLeft_ybeRight r).mp hybe with ⟨h1, -, -⟩
  dsimp only [derivedTripleMap]
  rw [map12_apply, map23_apply, derivedSol_apply, ← ybeLeft_apply, ← ybeRight_apply, h1 x y z,
    ← derivedOp_ybeLeft hr x y]

/-- **Soloviev's Theorem**: if $r : X \times X \to X \times X$ is a left non-degenerate
set-theoretic solution of the Yang--Baxter equation, then its derived map `derivedSol hr` is also
a solution of the Yang--Baxter equation. -/
theorem IsYBESolution.derivedSol (hybe : IsYBESolution r) (hr : IsLeftNondegenerate r) :
    IsYBESolution (YangBaxter.derivedSol hr) := by
  rw [isYBESolution_iff_forall]; intro a b c
  rcases surjective_derivedTripleMap hr (a, b, c) with ⟨⟨x, y, z⟩, hxyz⟩
  rw [← hxyz]
  calc
    map12 (YangBaxter.derivedSol hr)
        (map23 (YangBaxter.derivedSol hr)
          (map12 (YangBaxter.derivedSol hr) (derivedTripleMap r (x, y, z))))
      = map12 (YangBaxter.derivedSol hr)
          (map23 (YangBaxter.derivedSol hr) (derivedTripleMap r (map23 r (x, y, z)))) := by
        rw [← derivedTripleMap_map23 hybe hr]
    _ = map12 (YangBaxter.derivedSol hr)
          (derivedTripleMap r (map12 r (map23 r (x, y, z)))) := by
        rw [← derivedTripleMap_map12 hybe hr]
    _ = derivedTripleMap r (map23 r (map12 r (map23 r (x, y, z)))) := by
        rw [← derivedTripleMap_map23 hybe hr]
    _ = derivedTripleMap r (map12 r (map23 r (map12 r (x, y, z)))) := by
        rw [← (isYBESolution_iff_forall r).mp hybe x y z]
    _ = map23 (YangBaxter.derivedSol hr)
          (derivedTripleMap r (map23 r (map12 r (x, y, z)))) := derivedTripleMap_map12 hybe hr _
    _ = map23 (YangBaxter.derivedSol hr)
          (map12 (YangBaxter.derivedSol hr) (derivedTripleMap r (map12 r (x, y, z)))) := by
        rw [derivedTripleMap_map23 hybe hr]
    _ = map23 (YangBaxter.derivedSol hr)
          (map12 (YangBaxter.derivedSol hr)
            (map23 (YangBaxter.derivedSol hr) (derivedTripleMap r (x, y, z)))) := by
        rw [derivedTripleMap_map12 hybe hr]

/-- Left self-distributivity $x \triangleright_r (y \triangleright_r z) =
(x \triangleright_r y) \triangleright_r (x \triangleright_r z)$ of Soloviev's derived operation
for any left non-degenerate Yang--Baxter solution. -/
theorem IsYBESolution.derivedOp_left_distrib (hybe : IsYBESolution r)
    (hr : IsLeftNondegenerate r) (x y z : X) :
    derivedOp hr x (derivedOp hr y z) =
      derivedOp hr (derivedOp hr x y) (derivedOp hr x z) := by
  have h1 := ((isYBESolution_iff_ybeLeft_ybeRight (YangBaxter.derivedSol hr)).mp
    (hybe.derivedSol hr)).1 x y z
  simpa only [ybeLeft_apply, ybeRight_apply, derivedSol_apply] using h1.symm

end DerivedSolution
end YangBaxter

namespace Function

/-- If $r : X \times X \to X \times X$ is left non-degenerate and bijective, then its derived map
`YangBaxter.derivedSol hr` is bijective. -/
theorem Bijective.derivedSol {X : Type*} {r : X × X → X × X}
    (hr : YangBaxter.IsLeftNondegenerate r) (hbij : Function.Bijective r) :
    Function.Bijective (YangBaxter.derivedSol hr) :=
  (YangBaxter.derivedDrinfeldEquiv hr).bijective_iff.mp hbij

end Function

namespace YangBaxter
section InvolutiveCollapse
variable {X : Type*} {r : X × X → X × X}

/-- For any left non-degenerate involutive map $r : X \times X \to X \times X$, Soloviev's derived
operation collapses to the right projection $a \triangleright_r b = b$. -/
theorem derivedOp_eq_of_involutive (hinv : Function.Involutive r) (hr : IsLeftNondegenerate r)
    (a b : X) : derivedOp hr a b = b := by
  let y := (hr.leftPerm b).symm a
  have hy : ybeLeft r b y = a := hr.ybeLeft_leftPerm_symm_apply b a
  have hfst : (r (r (b, y))).1 = b := congr_arg Prod.fst (hinv (b, y))
  rw [ybe_pair_eq r b y, hy, ← ybeLeft_apply] at hfst
  simpa only [derivedOp_apply] using hfst

/-- Every left non-degenerate involutive Yang--Baxter solution has derived solution
`Prod.swap`. -/
theorem derivedSol_eq_swap_of_involutive (hinv : IsInvolutiveYBESolution r)
    (hr : IsLeftNondegenerate r) : derivedSol hr = Prod.swap :=
  funext fun ⟨a, b⟩ ↦ by
    have hI := ((isInvolutiveYBESolution_iff r).mp hinv).2
    rw [derivedSol_apply, derivedOp_eq_of_involutive hI hr, Prod.swap_prod_mk]

/-- Canonical Drinfel'd equivalence $\Phi_r(a, b) = (\lambda_a(b), a)$ from any left
non-degenerate involutive Yang--Baxter solution $r$ to `Prod.swap`. -/
noncomputable def involutiveDrinfeldEquivSwap (hinv : IsInvolutiveYBESolution r)
    (hr : IsLeftNondegenerate r) : DrinfeldEquiv r (Prod.swap : X × X → X × X) where
  toEquiv := derivedDrinfeldPerm hr
  map_sol' p := by
    change derivedDrinfeldPerm hr (r p) = Prod.swap (derivedDrinfeldPerm hr p)
    rw [derivedDrinfeldPerm_apply_sol hr p, derivedSol_eq_swap_of_involutive hinv hr]

theorem involutiveDrinfeldEquivSwap_def (hinv : IsInvolutiveYBESolution r)
    (hr : IsLeftNondegenerate r) :
    (involutiveDrinfeldEquivSwap hinv hr).toEquiv = derivedDrinfeldPerm hr := by rfl

@[simp, grind =] theorem involutiveDrinfeldEquivSwap_apply (hinv : IsInvolutiveYBESolution r)
    (hr : IsLeftNondegenerate r) (a b : X) :
    involutiveDrinfeldEquivSwap hinv hr (a, b) = (ybeLeft r a b, a) := by rfl

@[simp, grind =] theorem involutiveDrinfeldEquivSwap_symm_apply (hinv : IsInvolutiveYBESolution r)
    (hr : IsLeftNondegenerate r) (u v : X) :
    (involutiveDrinfeldEquivSwap hinv hr).symm (u, v) = (v, (hr.leftPerm v).symm u) := by rfl

end InvolutiveCollapse
end YangBaxter

namespace SkewLeftBrace

/-- For any skew left brace $A$, its Guarnieri--Vendramin braid solution is left
non-degenerate. -/
theorem isLeftNondegenerate_toBraidSolution (A : Type*) [SkewLeftBrace A] :
    YangBaxter.IsLeftNondegenerate (toBraidSolution A) :=
  isNondegenerateYBESolution_toBraidSolution.isLeftNondegenerate

/-- On any Rump left brace $A$, the Guarnieri--Vendramin skew-brace braid solution coincides with
the canonical cycle-set Yang--Baxter solution `YangBaxter.CycleSet.toYBE A`. -/
theorem toBraidSolution_eq_toYBE (A : Type*) [LeftBrace A] :
    toBraidSolution A = YangBaxter.CycleSet.toYBE A :=
  funext fun ⟨a, b⟩ ↦ by
    have h2 := LeftBrace.ybeRight_toYBE_eq_inv_mul a b
    rw [YangBaxter.ybeRight_apply] at h2
    refine Prod.ext ?_ ?_
    · rw [toBraidSolution_apply, lambdaFun_apply, LeftBrace.toYBE_eq, LeftBrace.lambda_apply]
    · rw [toBraidSolution_apply, rhoFun_apply, h2, LeftBrace.lambda_apply]

end SkewLeftBrace

namespace LeftBrace

/-- For any Rump left brace $A$, `SkewLeftBrace.toBraidSolution A` is an involutive Yang--Baxter
solution. -/
theorem isInvolutiveYBESolution_toBraidSolution (A : Type*) [LeftBrace A] :
    YangBaxter.IsInvolutiveYBESolution (SkewLeftBrace.toBraidSolution A) := by
  rw [SkewLeftBrace.toBraidSolution_eq_toYBE A]
  exact YangBaxter.CycleSet.isInvolutiveYBESolution_toYBE

/-- For any Rump left brace $A$, the derived solution of `SkewLeftBrace.toBraidSolution A` equals
the coordinate twist `Prod.swap`. -/
theorem derivedSol_toBraidSolution_eq_swap {A : Type*} [LeftBrace A]
    (hr : YangBaxter.IsLeftNondegenerate (SkewLeftBrace.toBraidSolution A)) :
    YangBaxter.derivedSol hr = Prod.swap :=
  YangBaxter.derivedSol_eq_swap_of_involutive (isInvolutiveYBESolution_toBraidSolution A) hr

end LeftBrace

namespace ZMod4LeftBrace

/-- On `ZMod4LeftBrace`, the canonical braid solution is Drinfel'd-equivalent to `Prod.swap`
yet admits no braided-set isomorphism `SolEquiv` to `Prod.swap`. -/
theorem nonempty_drinfeldEquiv_swap_and_isEmpty_solEquiv :
    Nonempty (YangBaxter.DrinfeldEquiv (SkewLeftBrace.toBraidSolution ZMod4LeftBrace)
      (Prod.swap : ZMod4LeftBrace × ZMod4LeftBrace → ZMod4LeftBrace × ZMod4LeftBrace)) ∧
    IsEmpty (YangBaxter.SolEquiv (SkewLeftBrace.toBraidSolution ZMod4LeftBrace)
      (Prod.swap : ZMod4LeftBrace × ZMod4LeftBrace → ZMod4LeftBrace × ZMod4LeftBrace)) :=
  ⟨⟨YangBaxter.involutiveDrinfeldEquivSwap
      (LeftBrace.isInvolutiveYBESolution_toBraidSolution ZMod4LeftBrace)
      (SkewLeftBrace.isLeftNondegenerate_toBraidSolution ZMod4LeftBrace)⟩,
    ⟨fun e ↦ toYBE_ne_swap
      ((SkewLeftBrace.toBraidSolution_eq_toYBE ZMod4LeftBrace).symm.trans
        ((YangBaxter.nonempty_solEquiv_swap_iff _).mp ⟨e⟩))⟩⟩

end ZMod4LeftBrace

namespace YangBaxter

/-- There exist finite nontrivial involutive non-degenerate Yang--Baxter solutions that are
Drinfel'd-equivalent yet not isomorphic via `SolEquiv`. -/
theorem exists_nontrivial_drinfeldEquiv_isEmpty_solEquiv :
    ∃ (X : Type) (r r' : X × X → X × X), Nontrivial X ∧
      IsInvolutiveYBESolution r ∧ IsNondegenerateYBESolution r ∧
      IsInvolutiveYBESolution r' ∧ IsNondegenerateYBESolution r' ∧
      Nonempty (DrinfeldEquiv r r') ∧ IsEmpty (SolEquiv r r') :=
  ⟨ZMod4LeftBrace, SkewLeftBrace.toBraidSolution ZMod4LeftBrace, Prod.swap, inferInstance,
    LeftBrace.isInvolutiveYBESolution_toBraidSolution ZMod4LeftBrace,
    SkewLeftBrace.isNondegenerateYBESolution_toBraidSolution,
    isInvolutiveYBESolution_swap, isNondegenerateYBESolution_swap,
    ZMod4LeftBrace.nonempty_drinfeldEquiv_swap_and_isEmpty_solEquiv⟩

/-- There exists a nontrivial non-degenerate (non-involutive) Yang--Baxter solution whose derived
solution is distinct from `Prod.swap`. -/
theorem exists_nontrivial_isYBESolution_derivedSol_ne_swap :
    ∃ (X : Type) (r : X × X → X × X) (hr : IsLeftNondegenerate r),
      Nontrivial X ∧ IsNondegenerateYBESolution r ∧ derivedSol hr ≠ Prod.swap := by
  rcases SkewLeftBrace.exists_nonabelian_trivial_skewLeftBrace with
    ⟨A, inst, hnt, htriv, x, y, hxy⟩
  let r := @SkewLeftBrace.toBraidSolution A inst
  have hnd : IsNondegenerateYBESolution r :=
    @SkewLeftBrace.isNondegenerateYBESolution_toBraidSolution A inst
  have hr : IsLeftNondegenerate r := hnd.isLeftNondegenerate
  refine ⟨A, r, hr, hnt, hnd, fun hswap ↦ hxy ?_⟩
  have htr := (@SkewLeftBrace.isTrivial_iff A inst).mp htriv
  have hlam : ∀ a b : A, ybeLeft r a b = b := fun a b ↦ by
    change @SkewLeftBrace.lambdaFun A inst a b = b
    rw [@SkewLeftBrace.lambdaFun_apply A inst, htr, neg_add_cancel_left]
  have hsymm : (hr.leftPerm x).symm y = y :=
    (hr.leftPerm x).injective <| by rw [Equiv.apply_symm_apply]; exact (hlam x y).symm
  have hrho : ybeRight r y x = -y + (x + y) := by
    change @SkewLeftBrace.rhoFun A inst y x = -y + (x + y)
    have hinv_y : y⁻¹ = -y := eq_neg_of_add_eq_zero_left
      (by rw [← htr, inv_mul_cancel, @SkewLeftBrace.one_eq_zero A inst])
    rw [@SkewLeftBrace.rhoFun_eq_lambdaFun_inv_mul A inst,
      show @SkewLeftBrace.lambdaFun A inst x y = y from hlam x y, hinv_y, htr, htr]
  have hop : derivedOp hr y x = -y + (x + y) := by rw [derivedOp_apply, hsymm, hrho, hlam]
  have h1 : derivedOp hr y x = x := by
    simpa only [derivedSol_apply, Prod.swap_prod_mk] using
      congr_arg Prod.fst (congr_fun hswap (y, x))
  rw [hop] at h1
  exact (add_neg_cancel_left y (x + y)).symm.trans (congr_arg (y + ·) h1)

end YangBaxter
