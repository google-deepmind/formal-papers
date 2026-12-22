module

public import PaperLib.GroupTheory.Semigroup.GreenRelations

/-!
# Regular $*$-Semigroups, Projections, and Green's Relations

Regular $*$-semigroups in the sense of Nordahl–Scheiblich, $*$-semigroup homomorphisms
`StarMulHom`, projections $P(S) = \{p \in S \mid p^2 = p = p^*\}$, the projection algebra
operations $\theta_p(q) = p q p$ (`RegularStarSemigroup.projOp`) and projection partial order
`RegularStarSemigroup.projLE`, equational characterizations of Green's relations $\mathcal{R}$,
$\mathcal{L}$, and $\mathcal{D}$, the 5-way characterization of inverse semigroups among regular
$*$-semigroups, and the projection friendship relations `projFriendLE` / `projFriend` giving the
canonical bijection $E(S) \simeq \mathcal{F}$.

## Main declarations

- `RegularStarSemigroup`, `InverseSemigroup.instRegularStarSemigroup`, `StarMulHom`,
  `StarMulHom.ofInverseSemigroup`: regular $*$-semigroups, $*$-morphisms, and the canonical
  embedding from `InverseSemigroup`.
- `RegularStarSemigroup.star_mul_self_mul_star`,
  `RegularStarSemigroup.isSemigroupInverse_star`, `RegularStarSemigroup.isRegular`,
  `RegularStarSemigroup.idempotents_eq`, `RegularStarSemigroup.ext`: core identities and
  extensionality.
- `RegularStarSemigroup.IsProjection`, `RegularStarSemigroup.projections`,
  `RegularStarSemigroup.mul_star_self_mem_projections`,
  `RegularStarSemigroup.star_mul_self_mem_projections`,
  `RegularStarSemigroup.mem_projections_iff_exists_mul_star`,
  `RegularStarSemigroup.mem_projections_iff_exists_star_mul`,
  `RegularStarSemigroup.conj_mem_projections`,
  `RegularStarSemigroup.mul_mem_idempotents_of_mem_projections`,
  `RegularStarSemigroup.idempotents_eq_mul_projections`,
  `RegularStarSemigroup.projections_subset_idempotents`: projections and $E(S) = P(S)^2$.
- `RegularStarSemigroup.projOp`, `RegularStarSemigroup.projOp_mem_projections`,
  `RegularStarSemigroup.projOp_self`, `RegularStarSemigroup.projOp_projOp`,
  `RegularStarSemigroup.projOp_projOp_self`, `RegularStarSemigroup.projOp_eq_projOp_comp`,
  `RegularStarSemigroup.projOp_four`: projection algebra operations and identities.
- `RegularStarSemigroup.projLE`, `RegularStarSemigroup.projLE_iff_mul_right`,
  `RegularStarSemigroup.projLE_iff_mul_left`, `RegularStarSemigroup.instPartialOrderProjections`,
  `RegularStarSemigroup.projLE_iff_idempotentPoset`: partial order on projections and agreement
  with `Semigroup.IdempotentPoset`.
- `RegularStarSemigroup.greenR_iff_mul_star_eq`,
  `RegularStarSemigroup.greenL_iff_star_mul_eq`,
  `RegularStarSemigroup.greenD_projections_iff`: Green's relations on regular $*$-semigroups.
- `RegularStarSemigroup.isInverseSemigroup_tfae`,
  `RegularStarSemigroup.toInverseSemigroup`: 5-way characterization of inverse semigroups among
  regular $*$-semigroups.
- `RegularStarSemigroup.projFriendLE`, `RegularStarSemigroup.projFriend`,
  `RegularStarSemigroup.projFriend_rfl`, `RegularStarSemigroup.projFriend_symm`,
  `RegularStarSemigroup.projLE_imp_projFriendLE`,
  `RegularStarSemigroup.projFriend_iff_greenR_mul_greenL`,
  `RegularStarSemigroup.projFriend_imp_greenD`,
  `RegularStarSemigroup.idempotentsEquivProjFriend`: projection friendship relations and the
  bijection $E(S) \simeq \mathcal{F}$.
- `RegularStarSemigroup.exists_nontrivial_noninverse`,
  `RegularStarSemigroup.exists_nontrivial_inverse`: nontrivial witnesses on the $2 \times 2$
  rectangular band and `Multiplicative ℤ`.

## References

* James East, *Presentations for Temperley-Lieb algebras*, arXiv:2101.02862 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

/-- A *regular $*$-semigroup* is a semigroup equipped with an involutive anti-automorphism
$s \mapsto s^*$ satisfying $s s^* s = s$ for all $s \in S$. -/
class RegularStarSemigroup (S : Type*) extends Semigroup S, StarMul S where
  /-- Every element $s \in S$ satisfies $s s^* s = s$. -/
  mul_star_mul_self : ∀ s : S, s * star s * s = s

/-- Every `InverseSemigroup` is canonically a `RegularStarSemigroup`. -/
instance (priority := 100) InverseSemigroup.instRegularStarSemigroup (S : Type*)
    [InverseSemigroup S] : RegularStarSemigroup S where
  mul_star_mul_self := InverseSemigroup.mul_star_mul_self

section StarMulHomSection

/-- A *$*$-semigroup homomorphism* ($*$-morphism) between multiplicative types with `star` is a
semigroup homomorphism $f : S \to_{\mathrm{mul}} T$ preserving `star`. -/
def StarMulHom (S T : Type*) [Mul S] [Star S] [Mul T] [Star T] : Type _ :=
  { f : S →ₙ* T // ∀ s : S, f (star s) = star (f s) }

namespace StarMulHom

variable {S T U V : Type*} [Mul S] [Star S] [Mul T] [Star T] [Mul U] [Star U] [Mul V] [Star V]

/-- Underlying multiplicative homomorphism of a `StarMulHom`. -/
def toMulHom (f : StarMulHom S T) : S →ₙ* T := f.val

/-- Definitional unfolding of `StarMulHom.toMulHom`. -/
lemma toMulHom_def (f : StarMulHom S T) : f.toMulHom = f.val := rfl

/-- Construct a `StarMulHom` from a multiplicative homomorphism preserving `star`. -/
def mk (f : S →ₙ* T) (hstar : ∀ s : S, f (star s) = star (f s)) : StarMulHom S T := ⟨f, hstar⟩

/-- Definitional unfolding of `StarMulHom.mk`. -/
lemma mk_def (f : S →ₙ* T) (hstar : ∀ s : S, f (star s) = star (f s)) :
    mk f hstar = ⟨f, hstar⟩ := rfl

/-- `FunLike` instance for `StarMulHom`. -/
instance instFunLike : FunLike (StarMulHom S T) S T where
  coe f := f.val
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

/-- `MulHomClass` instance for `StarMulHom`. -/
instance instMulHomClass : MulHomClass (StarMulHom S T) S T := ⟨fun f ↦ map_mul f.val⟩

/-- `StarHomClass` instance for `StarMulHom`. -/
instance instStarHomClass : StarHomClass (StarMulHom S T) S T := ⟨fun f ↦ f.property⟩

/-- Coercion of `StarMulHom.toMulHom` to a function agrees with `f`. -/
@[simp, grind =] theorem coe_toMulHom (f : StarMulHom S T) : ⇑f.toMulHom = f := rfl

/-- Coercion of `StarMulHom.mk` to a function recovers `f`. -/
@[simp, grind =] theorem coe_mk (f : S →ₙ* T) (hstar : ∀ s : S, f (star s) = star (f s)) :
    ⇑(mk f hstar) = f := rfl

/-- Extensionality for `StarMulHom`. -/
@[ext] theorem ext {f g : StarMulHom S T} (h : ∀ s : S, f s = g s) : f = g := DFunLike.ext f g h

variable (S) in
/-- Identity $*$-semigroup homomorphism on $S$. -/
def id : StarMulHom S S := mk (MulHom.id S) fun _ ↦ rfl

variable (S) in
/-- Definitional unfolding of `StarMulHom.id`. -/
lemma id_def : StarMulHom.id S = mk (MulHom.id S) (fun _ ↦ rfl) := rfl

/-- `StarMulHom S S` is inhabited by `StarMulHom.id S`. -/
instance instInhabited : Inhabited (StarMulHom S S) := ⟨id S⟩

/-- Evaluation of `StarMulHom.id S`. -/
@[simp, grind =] theorem id_apply (s : S) : StarMulHom.id S s = s := rfl

/-- Composition of $*$-semigroup homomorphisms. -/
def comp (g : StarMulHom T U) (f : StarMulHom S T) : StarMulHom S U :=
  mk (g.toMulHom.comp f.toMulHom) fun s ↦ by
    simp only [MulHom.comp_apply, coe_toMulHom, map_star]

/-- Definitional unfolding of `StarMulHom.comp` on underlying `MulHom`s. -/
lemma toMulHom_comp (g : StarMulHom T U) (f : StarMulHom S T) :
    (g.comp f).toMulHom = g.toMulHom.comp f.toMulHom := rfl

/-- Evaluation formula for `StarMulHom.comp`. -/
@[simp, grind =] theorem comp_apply (g : StarMulHom T U) (f : StarMulHom S T) (s : S) :
    g.comp f s = g (f s) := rfl

/-- Associativity of `StarMulHom.comp`. -/
@[simp, grind =] theorem comp_assoc (h : StarMulHom U V) (g : StarMulHom T U)
    (f : StarMulHom S T) : (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Right identity law for `StarMulHom.comp`. -/
@[simp, grind =] theorem comp_id (f : StarMulHom S T) : f.comp (id S) = f := rfl

/-- Left identity law for `StarMulHom.comp`. -/
@[simp, grind =] theorem id_comp (f : StarMulHom S T) : (id T).comp f = f := rfl

/-- Any semigroup homomorphism between inverse semigroups lifts canonically to a `StarMulHom`. -/
def ofInverseSemigroup {A B : Type*} [InverseSemigroup A] [InverseSemigroup B] (f : A →ₙ* B) :
    StarMulHom A B :=
  mk f (InverseSemigroup.map_star f)

/-- Definitional unfolding of `StarMulHom.ofInverseSemigroup`. -/
lemma ofInverseSemigroup_def {A B : Type*} [InverseSemigroup A] [InverseSemigroup B]
    (f : A →ₙ* B) : ofInverseSemigroup f = mk f (InverseSemigroup.map_star f) := rfl

/-- Coercion of `StarMulHom.ofInverseSemigroup f` agrees with `f`. -/
@[simp, grind =] theorem coe_ofInverseSemigroup {A B : Type*} [InverseSemigroup A]
    [InverseSemigroup B] (f : A →ₙ* B) : ⇑(ofInverseSemigroup f) = f := rfl

/-- Underlying multiplicative homomorphism of `StarMulHom.ofInverseSemigroup f` is `f`. -/
@[simp, grind =] theorem toMulHom_ofInverseSemigroup {A B : Type*} [InverseSemigroup A]
    [InverseSemigroup B] (f : A →ₙ* B) : (ofInverseSemigroup f).toMulHom = f := rfl

end StarMulHom

end StarMulHomSection

namespace RegularStarSemigroup

section CoreIdentities

variable {S : Type*} [RegularStarSemigroup S]

/-- In a regular $*$-semigroup, $s^* s s^* = s^*$ for every $s \in S$. -/
@[simp, grind =]
theorem star_mul_self_mul_star (s : S) : star s * s * star s = star s := by
  simpa only [star_star] using RegularStarSemigroup.mul_star_mul_self (star s)

/-- In a regular $*$-semigroup $S$, $s^*$ is a semigroup inverse of $s$ for every $s \in S$. -/
theorem isSemigroupInverse_star (s : S) : IsSemigroupInverse s (star s) :=
  ⟨RegularStarSemigroup.mul_star_mul_self s, star_mul_self_mul_star s⟩

variable (S) in
/-- Every regular $*$-semigroup is a regular semigroup (`Semigroup.IsRegular`). -/
theorem isRegular : Semigroup.IsRegular S := fun s ↦
  isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mpr ⟨star s, isSemigroupInverse_star s⟩

variable (S) in
/-- In a regular $*$-semigroup $S$, `InverseSemigroup.idempotents S` coincides with
$\{e \in S \mid \mathrm{IsIdempotentElem}\, e\}$. -/
theorem idempotents_eq : InverseSemigroup.idempotents S = {e : S | IsIdempotentElem e} := rfl

end CoreIdentities

section Extensionality

private lemma starMul_ext {S : Type*} [Mul S] {A B : StarMul S}
    (h : A.star = B.star) : A = B := by
  match A, B with
  | { toInvolutiveStar := { toStar := ⟨st₁⟩, .. }, .. },
    { toInvolutiveStar := { toStar := ⟨st₂⟩, .. }, .. } =>
    change st₁ = st₂ at h
    subst h; rfl

/-- Extensionality for `RegularStarSemigroup S`: two regular $*$-semigroup structures on $S$
with the same multiplication and `star` operation are equal. -/
@[ext]
theorem ext {S : Type*} {R₁ R₂ : RegularStarSemigroup S}
    (hmul : R₁.mul = R₂.mul) (hstar : R₁.star = R₂.star) : R₁ = R₂ := by
  match R₁, R₂ with
  | { toSemigroup := { toMul := ⟨m₁⟩, .. }, toStarMul := sm₁, .. },
    { toSemigroup := { toMul := ⟨m₂⟩, .. }, toStarMul := sm₂, .. } =>
    change m₁ = m₂ at hmul
    subst hmul
    have hsm : sm₁ = sm₂ := @starMul_ext S ⟨m₁⟩ sm₁ sm₂ hstar
    subst hsm; rfl

end Extensionality

section IdempotentStar

variable {S : Type*} [RegularStarSemigroup S]

/-- Idempotents in a regular $*$-semigroup are closed under `star`. -/
theorem star_mem_idempotents {e : S} (he : e ∈ InverseSemigroup.idempotents S) :
    star e ∈ InverseSemigroup.idempotents S := by
  rw [InverseSemigroup.mem_idempotents_iff, ← star_mul, InverseSemigroup.mem_idempotents_iff.mp he]

end IdempotentStar

section Projections

/-- An element $p \in S$ is a *projection* if it is a self-adjoint idempotent ($p^2 = p$ and
$p^* = p$). -/
def IsProjection {S : Type*} [Mul S] [Star S] (p : S) : Prop :=
  p * p = p ∧ star p = p

/-- Definitional unfolding of `RegularStarSemigroup.IsProjection`. -/
lemma isProjection_def {S : Type*} [Mul S] [Star S] (p : S) :
    IsProjection p = (p * p = p ∧ star p = p) := rfl

/-- Simp characterization of `RegularStarSemigroup.IsProjection`. -/
@[simp, grind =] theorem isProjection_iff {S : Type*} [Mul S] [Star S] {p : S} :
    IsProjection p ↔ p * p = p ∧ star p = p := Iff.rfl

/-- Idempotency of a projection. -/
lemma IsProjection.mul_self {S : Type*} [Mul S] [Star S] {p : S} (hp : IsProjection p) :
    p * p = p := hp.1

/-- Self-adjointness of a projection. -/
lemma IsProjection.star_eq {S : Type*} [Mul S] [Star S] {p : S} (hp : IsProjection p) :
    star p = p := hp.2

/-- Every projection is an idempotent element (`IsIdempotentElem`). -/
lemma IsProjection.isIdempotentElem {S : Type*} [Mul S] [Star S] {p : S} (hp : IsProjection p) :
    IsIdempotentElem p := hp.1

/-- The set $P(S) = \{p \in S \mid p^2 = p = p^*\}$ of projections. -/
def projections (S : Type*) [Mul S] [Star S] : Set S := {p : S | IsProjection p}

/-- Definitional unfolding of `RegularStarSemigroup.projections`. -/
lemma projections_def (S : Type*) [Mul S] [Star S] :
    projections S = {p : S | IsProjection p} := rfl

/-- Membership characterization for `RegularStarSemigroup.projections S`. -/
@[simp, grind =] theorem mem_projections_iff {S : Type*} [Mul S] [Star S] {p : S} :
    p ∈ projections S ↔ p * p = p ∧ star p = p := Iff.rfl

/-- Every projection is an idempotent: $P(S) \subseteq E(S)$. -/
theorem projections_subset_idempotents {S : Type*} [Semigroup S] [Star S] :
    projections S ⊆ InverseSemigroup.idempotents S := fun _ hp ↦ hp.1

variable {S : Type*} [RegularStarSemigroup S]

/-- For every $a \in S$, $a a^* \in P(S)$. -/
theorem mul_star_self_mem_projections (a : S) : a * star a ∈ projections S :=
  ⟨(isSemigroupInverse_star a).mul_right_idempotent, by rw [star_mul, star_star]⟩

/-- For every $a \in S$, $a^* a \in P(S)$. -/
theorem star_mul_self_mem_projections (a : S) : star a * a ∈ projections S :=
  ⟨(isSemigroupInverse_star a).mul_left_idempotent, by rw [star_mul, star_star]⟩

/-- Projection characterization via right star products: $p \in P(S) \iff \exists a \in S,\,
p = a a^*$. -/
theorem mem_projections_iff_exists_mul_star {p : S} :
    p ∈ projections S ↔ ∃ a : S, p = a * star a :=
  ⟨fun hp ↦ ⟨p, by rw [hp.2, hp.1]⟩,
    fun ⟨a, ha⟩ ↦ ha ▸ mul_star_self_mem_projections a⟩

/-- Projection characterization via left star products: $p \in P(S) \iff \exists a \in S,\,
p = a^* a$. -/
theorem mem_projections_iff_exists_star_mul {p : S} :
    p ∈ projections S ↔ ∃ a : S, p = star a * a :=
  ⟨fun hp ↦ ⟨p, by rw [hp.2, hp.1]⟩,
    fun ⟨a, ha⟩ ↦ ha ▸ star_mul_self_mem_projections a⟩

/-- Conjugating a projection $p \in P(S)$ by $a \in S$ yields a projection $a^* p a \in P(S)$. -/
theorem conj_mem_projections (a : S) {p : S} (hp : p ∈ projections S) :
    star a * p * a ∈ projections S := by
  have h : star a * p * a = star (p * a) * (p * a) := by
    calc star a * p * a = star a * (p * p) * a := by rw [hp.1]
      _ = (star a * star p) * (p * a) := by rw [hp.2]; simp only [mul_assoc]
      _ = star (p * a) * (p * a) := by rw [star_mul]
  exact h ▸ star_mul_self_mem_projections (p * a)

/-- The product of two projections in a regular $*$-semigroup is an idempotent. -/
theorem mul_mem_idempotents_of_mem_projections {p q : S} (hp : p ∈ projections S)
    (hq : q ∈ projections S) : p * q ∈ InverseSemigroup.idempotents S := by
  rw [InverseSemigroup.mem_idempotents_iff]
  calc (p * q) * (p * q) = p * (q * q) * (p * p) * q := by rw [hq.1, hp.1]; simp only [mul_assoc]
    _ = (p * q) * star (p * q) * (p * q) := by rw [star_mul, hp.2, hq.2]; simp only [mul_assoc]
    _ = p * q := RegularStarSemigroup.mul_star_mul_self (p * q)

variable (S) in
/-- Every idempotent in a regular $*$-semigroup is a product of two projections: $E(S) = P(S)^2$. -/
theorem idempotents_eq_mul_projections :
    InverseSemigroup.idempotents S =
      {e : S | ∃ p ∈ projections S, ∃ q ∈ projections S, e = p * q} := by
  ext e
  refine ⟨fun he ↦ ⟨e * star e, mul_star_self_mem_projections e,
      star e * e, star_mul_self_mem_projections e, ?_⟩,
    fun ⟨p, hp, q, hq, he⟩ ↦ he ▸ mul_mem_idempotents_of_mem_projections hp hq⟩
  calc e = e * star e * e := (RegularStarSemigroup.mul_star_mul_self e).symm
    _ = e * star (e * e) * e := by rw [InverseSemigroup.mem_idempotents_iff.mp he]
    _ = (e * star e) * (star e * e) := by rw [star_mul]; simp only [mul_assoc]

end Projections

section ProjectionAlgebraAndOrder

/-- The projection operation $\theta_p(q) = p q p$ on a multiplicative type $S$. -/
def projOp {S : Type*} [Mul S] (p q : S) : S := p * q * p

/-- Definitional unfolding of `RegularStarSemigroup.projOp`. -/
lemma projOp_def {S : Type*} [Mul S] (p q : S) : projOp p q = p * q * p := rfl

section ProjOpIdentities

variable {S : Type*} [RegularStarSemigroup S]

/-- For projections $p, q \in P(S)$, $\theta_p(q) = p q p \in P(S)$. -/
theorem projOp_mem_projections {p q : S} (hp : p ∈ projections S) (hq : q ∈ projections S) :
    projOp p q ∈ projections S := by
  have h : projOp p q = star p * q * p := by rw [projOp_def, hp.2]
  exact h ▸ conj_mem_projections p hq

/-- Every projection fixes itself: $\theta_p(p) = p$. -/
theorem projOp_self {p : S} (hp : p ∈ projections S) : projOp p p = p := by
  rw [projOp_def, hp.1, hp.1]

/-- Every projection operation $\theta_p$ is idempotent: $\theta_p(\theta_p(q)) = \theta_p(q)$. -/
theorem projOp_projOp {p : S} (hp : p ∈ projections S) (q : S) :
    projOp p (projOp p q) = projOp p q := by
  calc
    projOp p (projOp p q) = (p * p) * q * (p * p) := by simp only [projOp_def, mul_assoc]
    _ = projOp p q := by rw [hp.1, projOp_def]

/-- Projection absorption identity: $\theta_p(\theta_q(p)) = \theta_p(q)$. -/
theorem projOp_projOp_self {p q : S} (hp : p ∈ projections S) (hq : q ∈ projections S) :
    projOp p (projOp q p) = projOp p q := by
  have hqp : q * p ∈ InverseSemigroup.idempotents S :=
    mul_mem_idempotents_of_mem_projections hq hp
  calc
    projOp p (projOp q p) = p * (q * p * q) * p := rfl
    _ = p * ((q * p) * (q * p)) := by simp only [mul_assoc]
    _ = projOp p q := by rw [InverseSemigroup.mem_idempotents_iff.mp hqp, projOp_def, mul_assoc]

/-- Projection composition identity: $\theta_p(\theta_q(\theta_p(t))) = \theta_{\theta_p(q)}(t)$. -/
theorem projOp_eq_projOp_comp {M : Type*} [Semigroup M] (p q t : M) :
    projOp p (projOp q (projOp p t)) = projOp (projOp p q) t := by
  simp only [projOp_def, mul_assoc]

/-- Four-fold projection identity:
$\theta_q(\theta_p(\theta_q(\theta_p(t)))) = \theta_q(\theta_p(t))$. -/
theorem projOp_four {p q : S} (hp : p ∈ projections S) (hq : q ∈ projections S) (t : S) :
    projOp q (projOp p (projOp q (projOp p t))) = projOp q (projOp p t) := by
  have hpq : p * q ∈ InverseSemigroup.idempotents S :=
    mul_mem_idempotents_of_mem_projections hp hq
  have hqp : q * p ∈ InverseSemigroup.idempotents S :=
    mul_mem_idempotents_of_mem_projections hq hp
  calc
    projOp q (projOp p (projOp q (projOp p t))) =
        ((q * p) * (q * p)) * t * ((p * q) * (p * q)) := by
      simp only [projOp_def, mul_assoc]
    _ = projOp q (projOp p t) := by
      rw [InverseSemigroup.mem_idempotents_iff.mp hqp,
        InverseSemigroup.mem_idempotents_iff.mp hpq]
      simp only [projOp_def, mul_assoc]

end ProjOpIdentities

/-- The natural partial order on projections: $p \le q \iff p = q p q$. -/
def projLE {S : Type*} [Mul S] (p q : S) : Prop := p = q * p * q

/-- Definitional unfolding of `RegularStarSemigroup.projLE`. -/
lemma projLE_def {S : Type*} [Mul S] (p q : S) : projLE p q = (p = q * p * q) := rfl

/-- Simp characterization of `RegularStarSemigroup.projLE`. -/
@[simp, grind =] theorem projLE_iff {S : Type*} [Mul S] {p q : S} :
    projLE p q ↔ p = q * p * q := Iff.rfl

section ProjOrder

variable {S : Type*} [RegularStarSemigroup S]

/-- On projections $p, q \in P(S)$, $p \le q \iff p = p q$. -/
theorem projLE_iff_mul_right {p q : S} (hp : p ∈ projections S) (hq : q ∈ projections S) :
    projLE p q ↔ p = p * q := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc p = q * p * q := h
      _ = q * p * (q * q) := by rw [hq.1]
      _ = (q * p * q) * q := (mul_assoc _ _ _).symm
      _ = p * q := by rw [← h]
  · have hqp : p = q * p := by
      calc p = star p := hp.2.symm
        _ = star (p * q) := by rw [← h]
        _ = q * p := by rw [star_mul, hq.2, hp.2]
    exact h.trans (by rw [← hqp])

/-- On projections $p, q \in P(S)$, $p \le q \iff p = q p$. -/
theorem projLE_iff_mul_left {p q : S} (hp : p ∈ projections S) (hq : q ∈ projections S) :
    projLE p q ↔ p = q * p := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc p = q * p * q := h
      _ = (q * q) * p * q := by rw [hq.1]
      _ = q * (q * p * q) := by simp only [mul_assoc]
      _ = q * p := by rw [← h]
  · have hpq : p = p * q := by
      calc p = star p := hp.2.symm
        _ = star (q * p) := by rw [← h]
        _ = p * q := by rw [star_mul, hp.2, hq.2]
    exact hpq.trans (by rw [← h])

/-- Agreement of `projLE` with the Rees idempotent order on `Semigroup.IdempotentPoset S`. -/
theorem projLE_iff_idempotentPoset {p q : S} (hp : p ∈ projections S) (hq : q ∈ projections S) :
    projLE p q ↔
      (⟨p, hp.isIdempotentElem⟩ : Semigroup.IdempotentPoset S) ≤ ⟨q, hq.isIdempotentElem⟩ := by
  rw [Semigroup.IdempotentPoset.le_iff]
  exact ⟨fun h ↦ ⟨(projLE_iff_mul_right hp hq).mp h |>.symm,
      (projLE_iff_mul_left hp hq).mp h |>.symm⟩,
    fun ⟨hr, _⟩ ↦ (projLE_iff_mul_right hp hq).mpr hr.symm⟩

/-- Reflexivity of `projLE` on projections. -/
theorem projLE_refl {p : S} (hp : p ∈ projections S) : projLE p p :=
  (projOp_self hp).symm

/-- Transitivity of `projLE` on projections. -/
theorem projLE_trans {p q r : S} (hp : p ∈ projections S) (hq : q ∈ projections S)
    (hr : r ∈ projections S) (hpq : projLE p q) (hqr : projLE q r) : projLE p r :=
  (projLE_iff_idempotentPoset hp hr).mpr <|
    ((projLE_iff_idempotentPoset hp hq).mp hpq).trans
      ((projLE_iff_idempotentPoset hq hr).mp hqr)

/-- Antisymmetry of `projLE` on projections. -/
theorem projLE_antisymm {p q : S} (hp : p ∈ projections S) (hq : q ∈ projections S)
    (hpq : projLE p q) (hqp : projLE q p) : p = q :=
  congrArg Semigroup.IdempotentPoset.val <|
    le_antisymm ((projLE_iff_idempotentPoset hp hq).mp hpq)
      ((projLE_iff_idempotentPoset hq hp).mp hqp)

variable (S) in
/-- The partial order `projLE` on `↥(projections S)`. -/
instance instPartialOrderProjections : PartialOrder ↥(projections S) where
  le p q := projLE p.val q.val
  le_refl p := projLE_refl p.property
  le_trans p q r hpq hqr := projLE_trans p.property q.property r.property hpq hqr
  le_antisymm p q hpq hqp := Subtype.ext (projLE_antisymm p.property q.property hpq hqp)

/-- Simp characterization of the partial order on `↥(projections S)`. -/
@[simp, grind =] theorem projections_le_iff {p q : ↥(projections S)} :
    p ≤ q ↔ projLE p.val q.val := Iff.rfl

end ProjOrder

end ProjectionAlgebraAndOrder

section GreenRelationsAndInverseCharacterization

variable {S : Type*} [RegularStarSemigroup S]

/-- In a regular $*$-semigroup, $a \mathrel{\mathcal{R}} a a^*$ for every $a \in S$. -/
theorem greenR_mul_star_self (a : S) : Semigroup.GreenR a (a * star a) :=
  ⟨⟨a, by rw [← WithOne.coe_mul, RegularStarSemigroup.mul_star_mul_self]⟩,
    ⟨(star a : S), (WithOne.coe_mul a (star a)).symm⟩⟩

/-- In a regular $*$-semigroup, $a \mathrel{\mathcal{L}} a^* a$ for every $a \in S$. -/
theorem greenL_star_mul_self (a : S) : Semigroup.GreenL a (star a * a) :=
  ⟨⟨a, by rw [← WithOne.coe_mul, ← mul_assoc, RegularStarSemigroup.mul_star_mul_self]⟩,
    ⟨(star a : S), (WithOne.coe_mul (star a) a).symm⟩⟩

private lemma projLE_mul_star_of_greenRLE {a b : S} (h : Semigroup.GreenRLE a b) :
    projLE (a * star a) (b * star b) := by
  rw [projLE_iff_mul_left (mul_star_self_mem_projections a) (mul_star_self_mem_projections b)]
  obtain ⟨u, hu⟩ := h
  refine WithOne.cases_on u (fun h1 ↦ ?_) (fun x hx ↦ ?_) hu
  · have hab : b = a := WithOne.coe_inj.mp ((mul_one _).symm.trans h1)
    rw [hab]
    calc
      a * star a = (a * star a * a) * star a := by rw [RegularStarSemigroup.mul_star_mul_self]
      _ = (a * star a) * (a * star a) := by simp only [mul_assoc]
  · have hbx : b * x = a := WithOne.coe_inj.mp ((WithOne.coe_mul b x).trans hx)
    calc
      a * star a = (b * x) * star a := by rw [hbx]
      _ = (b * star b * b) * x * star a := by rw [RegularStarSemigroup.mul_star_mul_self]
      _ = (b * star b) * (a * star a) := by rw [← hbx]; simp only [mul_assoc]

private lemma projLE_star_mul_of_greenLLE {a b : S} (h : Semigroup.GreenLLE a b) :
    projLE (star a * a) (star b * b) := by
  rw [projLE_iff_mul_right (star_mul_self_mem_projections a) (star_mul_self_mem_projections b)]
  obtain ⟨u, hu⟩ := h
  refine WithOne.cases_on u (fun h1 ↦ ?_) (fun x hx ↦ ?_) hu
  · have hab : b = a := WithOne.coe_inj.mp ((one_mul _).symm.trans h1)
    rw [hab]
    calc
      star a * a = star a * (a * star a * a) := by rw [RegularStarSemigroup.mul_star_mul_self]
      _ = (star a * a) * (star a * a) := by simp only [mul_assoc]
  · have hxb : x * b = a := WithOne.coe_inj.mp ((WithOne.coe_mul x b).trans hx)
    calc
      star a * a = star a * (x * b) := by rw [hxb]
      _ = star a * (x * (b * star b * b)) := by rw [RegularStarSemigroup.mul_star_mul_self]
      _ = (star a * a) * (star b * b) := by rw [← hxb]; simp only [mul_assoc]

/-- In a regular $*$-semigroup, $a \mathrel{\mathcal{R}} b \iff a a^* = b b^*$. -/
theorem greenR_iff_mul_star_eq {a b : S} : Semigroup.GreenR a b ↔ a * star a = b * star b := by
  refine ⟨fun ⟨hab, hba⟩ ↦ projLE_antisymm (mul_star_self_mem_projections a)
      (mul_star_self_mem_projections b)
      (projLE_mul_star_of_greenRLE hab) (projLE_mul_star_of_greenRLE hba),
    fun h ↦ ⟨⟨(star b * a : S), by rw [← WithOne.coe_mul, ← mul_assoc, ← h,
        RegularStarSemigroup.mul_star_mul_self]⟩,
      ⟨(star a * b : S), by rw [← WithOne.coe_mul, ← mul_assoc, h,
        RegularStarSemigroup.mul_star_mul_self]⟩⟩⟩

/-- In a regular $*$-semigroup, $a \mathrel{\mathcal{L}} b \iff a^* a = b^* b$. -/
theorem greenL_iff_star_mul_eq {a b : S} : Semigroup.GreenL a b ↔ star a * a = star b * b := by
  refine ⟨fun ⟨hab, hba⟩ ↦ projLE_antisymm (star_mul_self_mem_projections a)
      (star_mul_self_mem_projections b)
      (projLE_star_mul_of_greenLLE hab) (projLE_star_mul_of_greenLLE hba),
    fun h ↦ ⟨⟨(a * star b : S), by rw [← WithOne.coe_mul, mul_assoc, ← h, ← mul_assoc,
        RegularStarSemigroup.mul_star_mul_self]⟩,
      ⟨(b * star a : S), by rw [← WithOne.coe_mul, mul_assoc, h, ← mul_assoc,
        RegularStarSemigroup.mul_star_mul_self]⟩⟩⟩

/-- Two projections $p, q \in P(S)$ are $\mathcal{D}$-related iff $\exists a \in S,\,
a a^* = p \land a^* a = q$. -/
theorem greenD_projections_iff {p q : S} (hp : p ∈ projections S) (hq : q ∈ projections S) :
    Semigroup.GreenD p q ↔ ∃ a : S, a * star a = p ∧ star a * a = q := by
  refine ⟨fun ⟨c, hpc, hcq⟩ ↦ ⟨star c, ?_, ?_⟩, fun ⟨a, hap, haq⟩ ↦ ⟨star a, ?_, ?_⟩⟩
  · rw [star_star, ← greenL_iff_star_mul_eq.mp hpc, hp.2, hp.1]
  · rw [star_star, greenR_iff_mul_star_eq.mp hcq, hq.2, hq.1]
  · rw [greenL_iff_star_mul_eq, star_star, hap, hp.2, hp.1]
  · rw [greenR_iff_mul_star_eq, star_star, haq, hq.2, hq.1]

variable (S) in
/-- Five-way characterization of when a regular $*$-semigroup is an inverse semigroup. -/
theorem isInverseSemigroup_tfae :
    [Semigroup.HasUniqueInverses S,
     InverseSemigroup.idempotents S = projections S,
     ∀ p q : S, p ∈ projections S → q ∈ projections S → p * q ∈ projections S,
     ∀ p q : S, p ∈ projections S → q ∈ projections S → p * q = q * p,
     ∀ p q : S, p ∈ projections S → q ∈ projections S → projOp q p = projOp p q].TFAE := by
  tfae_have 1 → 2 := fun hU ↦ Set.Subset.antisymm (fun e he ↦ ⟨he, by
    have he_inv : IsSemigroupInverse e e :=
      ⟨by rw [InverseSemigroup.mem_idempotents_iff.mp he,
          InverseSemigroup.mem_idempotents_iff.mp he],
        by rw [InverseSemigroup.mem_idempotents_iff.mp he,
          InverseSemigroup.mem_idempotents_iff.mp he]⟩
    exact (hU e).unique (isSemigroupInverse_star e) he_inv⟩) projections_subset_idempotents
  tfae_have 2 → 3 := fun hEP p q hp hq ↦
    hEP ▸ mul_mem_idempotents_of_mem_projections hp hq
  tfae_have 3 → 4 := fun hMul p q hp hq ↦ by
    have hst := (hMul p q hp hq).2
    rwa [star_mul, hp.2, hq.2, eq_comm] at hst
  tfae_have 4 → 5 := fun hComm p q hp hq ↦ by
    calc
      projOp q p = q * p * q := rfl
      _ = (p * q) * q := by rw [hComm q p hq hp]
      _ = p * (q * q) := mul_assoc _ _ _
      _ = p * q := by rw [hq.1]
      _ = (p * p) * q := by rw [hp.1]
      _ = p * (p * q) := mul_assoc _ _ _
      _ = p * (q * p) := by rw [hComm p q hp hq]
      _ = projOp p q := (mul_assoc _ _ _).symm
  tfae_have 5 → 3 := fun hProj p q hp hq ↦ by
    have hpq : (p * q) * (p * q) = p * q := mul_mem_idempotents_of_mem_projections hp hq
    have heq : p * q = projOp p q := by
      calc
        p * q = (p * q) * (p * q) := hpq.symm
        _ = p * (q * p * q) := by simp only [mul_assoc]
        _ = p * projOp q p := rfl
        _ = p * (p * q * p) := by rw [hProj p q hp hq, projOp_def]
        _ = (p * p) * (q * p) := by simp only [mul_assoc]
        _ = projOp p q := by rw [hp.1, projOp_def, mul_assoc]
    exact heq ▸ projOp_mem_projections hp hq
  tfae_have 4 → 1 := fun hComm ↦ Semigroup.hasUniqueInverses_iff_isRegular_and_comm.mpr
    ⟨isRegular S, fun e f he hf ↦ by
      have he' : e ∈ InverseSemigroup.idempotents S := he
      have hf' : f ∈ InverseSemigroup.idempotents S := hf
      rw [idempotents_eq_mul_projections] at he' hf'
      obtain ⟨p₁, hp₁, q₁, hq₁, rfl⟩ := he'
      obtain ⟨p₂, hp₂, q₂, hq₂, rfl⟩ := hf'
      calc
        (p₁ * q₁) * (p₂ * q₂) = p₁ * (q₁ * p₂) * q₂ := by simp only [mul_assoc]
        _ = (p₁ * p₂) * (q₁ * q₂) := by rw [hComm q₁ p₂ hq₁ hp₂]; simp only [mul_assoc]
        _ = (p₂ * p₁) * (q₂ * q₁) := by rw [hComm p₁ p₂ hp₁ hp₂, hComm q₁ q₂ hq₁ hq₂]
        _ = p₂ * (p₁ * q₂) * q₁ := by simp only [mul_assoc]
        _ = (p₂ * q₂) * (p₁ * q₁) := by rw [hComm p₁ q₂ hp₁ hq₂]; simp only [mul_assoc]⟩
  tfae_finish

variable (S) in
/-- Construct an `InverseSemigroup S` instance (preserving `*` and `star`) from a
`RegularStarSemigroup S` whose projections commute. -/
@[instance_reducible]
def toInverseSemigroup
    (h : ∀ p q : S, p ∈ projections S → q ∈ projections S → p * q = q * p) :
    InverseSemigroup S where
  mul_star_mul_self := RegularStarSemigroup.mul_star_mul_self
  comm_of_idempotent {e f} he hf :=
    (Semigroup.hasUniqueInverses_iff_isRegular_and_comm.mp
      (((isInverseSemigroup_tfae S).out 1 4).mpr h)).2 he hf

end GreenRelationsAndInverseCharacterization

section FriendshipAndIdempotentBijection

/-- The friendship quasi-order on projections: $p \le_{\mathcal{F}} q \iff p = p q p$. -/
def projFriendLE {S : Type*} [Mul S] (p q : S) : Prop := p = p * q * p

/-- Definitional unfolding of `RegularStarSemigroup.projFriendLE`. -/
lemma projFriendLE_def {S : Type*} [Mul S] (p q : S) : projFriendLE p q = (p = p * q * p) := rfl

/-- Simp characterization of `RegularStarSemigroup.projFriendLE`. -/
@[simp, grind =] theorem projFriendLE_iff {S : Type*} [Mul S] {p q : S} :
    projFriendLE p q ↔ p = p * q * p := Iff.rfl

/-- The friendship relation on projections: $p \mathrel{\mathcal{F}} q \iff p = p q p \land
q = q p q$. -/
def projFriend {S : Type*} [Mul S] (p q : S) : Prop := projFriendLE p q ∧ projFriendLE q p

/-- Definitional unfolding of `RegularStarSemigroup.projFriend`. -/
lemma projFriend_def {S : Type*} [Mul S] (p q : S) :
    projFriend p q = (projFriendLE p q ∧ projFriendLE q p) := rfl

/-- Simp characterization of `RegularStarSemigroup.projFriend`. -/
@[simp, grind =] theorem projFriend_iff {S : Type*} [Mul S] {p q : S} :
    projFriend p q ↔ projFriendLE p q ∧ projFriendLE q p := Iff.rfl

/-- Symmetry of `RegularStarSemigroup.projFriend`. -/
@[symm] theorem projFriend_symm {S : Type*} [Mul S] {p q : S} (h : projFriend p q) :
    projFriend q p := ⟨h.2, h.1⟩

variable {S : Type*} [RegularStarSemigroup S]

/-- Reflexivity of `RegularStarSemigroup.projFriend` on projections. -/
theorem projFriend_rfl {p : S} (hp : p ∈ projections S) : projFriend p p :=
  ⟨(projOp_self hp).symm, (projOp_self hp).symm⟩

/-- On projections, the projection partial order `projLE` implies `projFriendLE`. -/
theorem projLE_imp_projFriendLE {p q : S} (hp : p ∈ projections S) (hq : q ∈ projections S)
    (h : projLE p q) : projFriendLE p q := by
  have hpq : p = p * q := (projLE_iff_mul_right hp hq).mp h
  rw [projFriendLE_iff, ← hpq, hp.1]

/-- Characterization of projection friendship via Green's relations: $p \mathrel{\mathcal{F}} q
\iff p \mathrel{\mathcal{R}} p q \land p q \mathrel{\mathcal{L}} q$. -/
theorem projFriend_iff_greenR_mul_greenL {p q : S} (hp : p ∈ projections S)
    (hq : q ∈ projections S) :
    projFriend p q ↔ Semigroup.GreenR p (p * q) ∧ Semigroup.GreenL (p * q) q := by
  rw [projFriend_iff, projFriendLE_iff, projFriendLE_iff, greenR_iff_mul_star_eq,
    greenL_iff_star_mul_eq]
  have h1 : p * star p = p := by rw [hp.2, hp.1]
  have h2 : (p * q) * star (p * q) = p * q * p := by
    rw [star_mul, hp.2, hq.2, mul_assoc p q (q * p), ← mul_assoc q q p, hq.1, mul_assoc]
  have h3 : star (p * q) * (p * q) = q * p * q := by
    calc
      star (p * q) * (p * q) = (star q * star p) * (p * q) := by rw [star_mul]
      _ = q * (p * p) * q := by rw [hp.2, hq.2]; simp only [mul_assoc]
      _ = q * p * q := by rw [hp.1]
  have h4 : star q * q = q := by rw [hq.2, hq.1]
  rw [h1, h2, h3, h4, eq_comm (a := q * p * q) (b := q)]

/-- Any two friendly projections are $\mathcal{D}$-related: $p \mathrel{\mathcal{F}} q \implies
p \mathrel{\mathcal{D}} q$. -/
theorem projFriend_imp_greenD {p q : S} (hp : p ∈ projections S) (hq : q ∈ projections S)
    (h : projFriend p q) : Semigroup.GreenD p q :=
  Semigroup.exists_greenL_and_greenR_iff.mpr
    ⟨p * q, (projFriend_iff_greenR_mul_greenL hp hq).mp h⟩

variable (S) in
/-- Canonical bijection $E(S) \simeq \mathcal{F}$ between idempotents and friendly pairs of
projections, sending $e \in E(S)$ to $(e e^*, e^* e)$ with inverse $(p, q) \mapsto p q$. -/
def idempotentsEquivProjFriend :
    ↥(InverseSemigroup.idempotents S) ≃
      {pq : ↥(projections S) × ↥(projections S) // projFriend pq.1.val pq.2.val} where
  toFun e :=
    ⟨(⟨e.val * star e.val, mul_star_self_mem_projections e.val⟩,
      ⟨star e.val * e.val, star_mul_self_mem_projections e.val⟩),
     ⟨by
        have he : e.val * e.val = e.val := e.property
        have hse : star e.val * star e.val = star e.val := by rw [← star_mul, he]
        calc e.val * star e.val = (e.val * star e.val * e.val) * star e.val := by
              rw [RegularStarSemigroup.mul_star_mul_self]
          _ = e.val * (star e.val * star e.val) * (e.val * e.val) * star e.val := by rw [hse, he]
          _ = (e.val * star e.val) * (star e.val * e.val) * (e.val * star e.val) := by
            simp only [mul_assoc],
      by
        have he : e.val * e.val = e.val := e.property
        have hse : star e.val * star e.val = star e.val := by rw [← star_mul, he]
        calc star e.val * e.val = (star e.val * e.val * star e.val) * e.val := by
              rw [star_mul_self_mul_star]
          _ = star e.val * (e.val * e.val) * (star e.val * star e.val) * e.val := by rw [he, hse]
          _ = (star e.val * e.val) * (e.val * star e.val) * (star e.val * e.val) := by
            simp only [mul_assoc]⟩⟩
  invFun pq := ⟨pq.val.1.val * pq.val.2.val,
    mul_mem_idempotents_of_mem_projections pq.val.1.property pq.val.2.property⟩
  left_inv e := Subtype.ext <| by
    have hse : star e.val * star e.val = star e.val := by rw [← star_mul, e.property]
    calc (e.val * star e.val) * (star e.val * e.val) =
      e.val * (star e.val * star e.val) * e.val := by
          simp only [mul_assoc]
      _ = e.val * star e.val * e.val := by rw [hse]
      _ = e.val := RegularStarSemigroup.mul_star_mul_self e.val
  right_inv pq := by
    rcases pq with ⟨⟨⟨p, hp⟩, ⟨q, hq⟩⟩, hpq⟩
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · calc (p * q) * star (p * q) = p * (q * q) * p := by
            rw [star_mul, hp.2, hq.2]; simp only [mul_assoc]
        _ = p * q * p := by rw [hq.1]
        _ = p := hpq.1.symm
    · calc star (p * q) * (p * q) = q * (p * p) * q := by
            rw [star_mul, hp.2, hq.2]; simp only [mul_assoc]
        _ = q * p * q := by rw [hp.1]
        _ = q := hpq.2.symm

/-- First projection component of `idempotentsEquivProjFriend e`. -/
@[simp, grind =] theorem idempotentsEquivProjFriend_apply_fst
    (e : ↥(InverseSemigroup.idempotents S)) :
    ((idempotentsEquivProjFriend S e).val.1 : S) = e.val * star e.val := rfl

/-- Second projection component of `idempotentsEquivProjFriend e`. -/
@[simp, grind =] theorem idempotentsEquivProjFriend_apply_snd
    (e : ↥(InverseSemigroup.idempotents S)) :
    ((idempotentsEquivProjFriend S e).val.2 : S) = star e.val * e.val := rfl

/-- Underlying idempotent of `(idempotentsEquivProjFriend S).symm pq`. -/
@[simp, grind =] theorem idempotentsEquivProjFriend_symm_apply
    (pq : {pq : ↥(projections S) × ↥(projections S) // projFriend pq.1.val pq.2.val}) :
    (((idempotentsEquivProjFriend S).symm pq : ↥(InverseSemigroup.idempotents S)) : S) =
      pq.val.1.val * pq.val.2.val := rfl

end FriendshipAndIdempotentBijection

section NontrivialWitnesses

@[instance_reducible]
private def boolRectBand : RegularStarSemigroup (Bool × Bool) where
  mul x y := (x.1, y.2)
  mul_assoc _ _ _ := rfl
  star x := (x.2, x.1)
  star_involutive _ := rfl
  star_mul _ _ := rfl
  mul_star_mul_self _ := rfl

/-- Non-vacuity witness: the $2 \times 2$ rectangular band on `Bool × Bool` with $(a, b)(c, d) =
(a, d)$ and $(a, b)^* = (b, a)$ is a nontrivial regular $*$-semigroup that is not an inverse
semigroup. -/
theorem exists_nontrivial_noninverse :
    ∃ (S : Type) (_ : RegularStarSemigroup S) (_ : Nontrivial S),
      ¬ Semigroup.HasUniqueInverses S := by
  refine ⟨Bool × Bool, boolRectBand, inferInstance, fun hU ↦ ?_⟩
  let : RegularStarSemigroup (Bool × Bool) := boolRectBand
  have hComm := ((isInverseSemigroup_tfae (Bool × Bool)).out 1 4).mp hU
  have hf : ((false, false) : Bool × Bool) ∈ projections (Bool × Bool) := ⟨rfl, rfl⟩
  have ht : ((true, true) : Bool × Bool) ∈ projections (Bool × Bool) := ⟨rfl, rfl⟩
  have heq := hComm (false, false) (true, true) hf ht
  have hft : ((false, false) * (true, true)).1 = false := rfl
  have htf : ((true, true) * (false, false)).1 = true := rfl
  rw [← heq] at htf
  exact Bool.false_ne_true (hft.symm.trans htf)

@[instance_reducible]
private def multIntInverseSemigroup : InverseSemigroup (Multiplicative ℤ) where
  star x := x⁻¹
  star_involutive x := inv_inv x
  star_mul x y := mul_inv_rev x y
  mul_star_mul_self x := by simp only [mul_inv_cancel, one_mul]
  comm_of_idempotent {e f} he hf := by
    have he1 : e = 1 := mul_left_cancel (he.trans (mul_one e).symm)
    have hf1 : f = 1 := mul_left_cancel (hf.trans (mul_one f).symm)
    rw [he1, hf1]

/-- Non-vacuity witness: `Multiplicative ℤ` equipped with group inversion is a nontrivial
regular $*$-semigroup that is an inverse semigroup. -/
theorem exists_nontrivial_inverse :
    ∃ (S : Type) (R : RegularStarSemigroup S) (_ : Nontrivial S),
      @Semigroup.HasUniqueInverses S R.toSemigroup :=
  ⟨Multiplicative ℤ,
    @InverseSemigroup.instRegularStarSemigroup (Multiplicative ℤ) multIntInverseSemigroup,
    inferInstance, Semigroup.Group.hasUniqueInverses (Multiplicative ℤ)⟩

end NontrivialWitnesses

end RegularStarSemigroup
