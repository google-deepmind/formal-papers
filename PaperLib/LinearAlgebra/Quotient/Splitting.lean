module

public import PaperLib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Projection

/-!
# Linear Retraction Splittings and Affine Parametrization of Filtration Splittings

This module develops linear retraction splittings of a submodule inclusion
$\iota_U : U \hookrightarrow V$ over semirings and rings:
- over any semiring $k$, the retraction predicate `Submodule.IsRetractionSplitting`
  ($r \circ \iota_U = \mathrm{id}_U$), concrete positive and negative `[Nontrivial k]` witnesses on
  $k \times k$ (`Submodule.fstKerSnd`), and the bundled carrier `Submodule.RetractionSplitting`
  equipped with `FunLike` and `LinearMapClass` instances;
- over any ring $k$, section-induced retractions `Submodule.retractionOfMkQRightInverse` and
  `Submodule.retractionSplittingOfMkQRightInverse` sending $v \mapsto v - s(\pi_U(v))$ for right
  inverses $s$ of `Submodule.mkQ`, complementary-submodule characterizations (`IsCompl`) and the
  equivalence `Submodule.retractionSplittingEquivIsCompl` with direct-sum complements of $U$, and
  canonical projective-quotient splittings `Submodule.mkQRetractionSplitting` induced by
  `Submodule.mkQSection`;
- over any ring $k$, the basepointed affine bijections `Submodule.splittingEquivHom` and
  `Submodule.piSplittingEquivPiHom` identifying retraction splittings with quotient homomorphisms
  $(V / U) \to_k U$ for a single submodule and across arbitrary indexed families of submodules.

## Main declarations

- `Submodule.IsRetractionSplitting`: predicate on $r : V \to_k U$ over a semiring $k$ asserting
  $r \circ \iota_U = \mathrm{id}_U$.
- `Submodule.fstKerSnd`, `Submodule.fstKerSndSplitting`: concrete first-coordinate retraction from
  $k \times k$ onto $\ker(\mathrm{pr}_2)$, together with `[Nontrivial k]` proper-submodule positive
  and negative witnesses `Submodule.exists_isRetractionSplitting` and
  `Submodule.exists_not_isRetractionSplitting`.
- `Submodule.RetractionSplitting`: bundled subtype of $k$-linear retraction splittings
  $r : V \to_k U$, equipped with `FunLike` and `LinearMapClass` instances.
- `Submodule.retractionOfMkQRightInverse`, `Submodule.retractionSplittingOfMkQRightInverse`:
  retraction splitting $v \mapsto v - s(\pi_U(v))$ induced by any right inverse $s$ of
  `Submodule.mkQ` over a ring $k$, with kernel $\mathrm{im}(s)$ complementary to $U$.
- `Submodule.retractionSplittingEquivIsCompl`: canonical bijection between
  `Submodule.RetractionSplitting U` and `{ W : Submodule k V // IsCompl U W }` sending $r$ to
  $\ker(r)$ and $W$ to `Submodule.projectionOnto`.
- `Submodule.mkQRetractionSplitting`: canonical retraction splitting of $U \hookrightarrow V$ when
  $V / U$ satisfies `Module.Projective`, induced by `Submodule.mkQSection`.
- `Submodule.splittingEquivHom`, `Submodule.piSplittingEquivPiHom`: basepointed equivalences
  $((V / U) \to_k U) \simeq \mathrm{Split}_k(U, V)$ and
  $(\prod_j ((V_j / U_j) \to_k U_j)) \simeq \prod_j \mathrm{Split}_k(U_j, V_j)$.

## References

* R. García-Delgado, *Homogeneous quadratic Lie super algebras*, arXiv:2411.08830 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Submodule

section SemiringRetractionPred

variable {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]

/-- Over a semiring $k$, a $k$-linear map $r : V \to_k U$ satisfies
`Submodule.IsRetractionSplitting` for a submodule $U \le V$ if it is a linear retraction of the
canonical inclusion `Submodule.subtype`, i.e., $r \circ \iota_U = \mathrm{id}_U$. -/
def IsRetractionSplitting (U : Submodule k V) (r : V →ₗ[k] U) : Prop :=
  r ∘ₗ U.subtype = LinearMap.id

/-- Definitional characterization of `Submodule.IsRetractionSplitting` as the linear-map identity
`r ∘ₗ U.subtype = LinearMap.id`. -/
theorem isRetractionSplitting_def (U : Submodule k V) (r : V →ₗ[k] U) :
    U.IsRetractionSplitting r ↔ r ∘ₗ U.subtype = LinearMap.id :=
  Iff.rfl

/-- Over a semiring $k$, a $k$-linear map $r : V \to_k U$ satisfies
`Submodule.IsRetractionSplitting` if and only if $r(x) = x$ for every $x \in U$. -/
@[simp, grind =]
theorem isRetractionSplitting_iff {U : Submodule k V} {r : V →ₗ[k] U} :
    U.IsRetractionSplitting r ↔ ∀ x : U, r (x : V) = x := by
  rw [isRetractionSplitting_def, LinearMap.ext_iff]
  rfl

/-- Over a semiring $k$, if $r : V \to_k U$ satisfies `Submodule.IsRetractionSplitting`, then
evaluating $r$ at any $x \in V$ belonging to $U$ yields $\langle x, hx\rangle \in U$. -/
theorem IsRetractionSplitting.apply_mem {U : Submodule k V} {r : V →ₗ[k] U}
    (hr : U.IsRetractionSplitting r) {x : V} (hx : x ∈ U) :
    r x = ⟨x, hx⟩ :=
  isRetractionSplitting_iff.mp hr ⟨x, hx⟩

/-- Over a semiring $k$, every $k$-linear map $r : V \to_k U$ satisfying
`Submodule.IsRetractionSplitting` is surjective onto $U$. -/
theorem IsRetractionSplitting.surjective {U : Submodule k V} {r : V →ₗ[k] U}
    (hr : U.IsRetractionSplitting r) :
    Function.Surjective r :=
  fun x ↦ ⟨(x : V), isRetractionSplitting_iff.mp hr x⟩

end SemiringRetractionPred

section ProdRetractionWitness

variable (k : Type*) [Semiring k]

/-- For a semiring $k$, `Submodule.fstKerSnd` is the $k$-linear first-coordinate retraction from
$k \times k$ onto the kernel of the second projection `LinearMap.snd`, sending $(x, y)$ to
$(x, 0)$. -/
def fstKerSnd : (k × k) →ₗ[k] LinearMap.ker (LinearMap.snd k k k) :=
  ((LinearMap.inl k k k).codRestrict (LinearMap.ker (LinearMap.snd k k k)) fun _ ↦ rfl) ∘ₗ
    LinearMap.fst k k k

/-- Definitional unfolding of `Submodule.fstKerSnd` via `LinearMap.inl`, `LinearMap.codRestrict`,
and `LinearMap.fst`. -/
theorem fstKerSnd_def :
    fstKerSnd k =
      (((LinearMap.inl k k k).codRestrict (LinearMap.ker (LinearMap.snd k k k)) fun _ ↦ rfl) ∘ₗ
        LinearMap.fst k k k) :=
  rfl

/-- Evaluating `Submodule.fstKerSnd` at $p \in k \times k$ and coercing to $k \times k$ yields
$(p_1, 0)$. -/
@[simp, grind =]
theorem coe_fstKerSnd_apply (p : k × k) :
    (fstKerSnd k p : k × k) = (p.1, 0) :=
  rfl

/-- Over a nontrivial semiring $k$, the kernel of the second projection `LinearMap.snd` on
$k \times k$ is a nonzero submodule. -/
theorem ker_snd_ne_bot [Nontrivial k] :
    LinearMap.ker (LinearMap.snd k k k) ≠ ⊥ := by
  intro h
  have hmem : ((1 : k), (0 : k)) ∈ LinearMap.ker (LinearMap.snd k k k) := rfl
  rw [h, Submodule.mem_bot] at hmem
  exact one_ne_zero (congrArg Prod.fst hmem)

/-- Over a nontrivial semiring $k$, the kernel of the second projection `LinearMap.snd` on
$k \times k$ is a proper submodule of $k \times k$. -/
theorem ker_snd_ne_top [Nontrivial k] :
    LinearMap.ker (LinearMap.snd k k k) ≠ ⊤ := by
  intro h
  have hmem : ((0 : k), (1 : k)) ∈ (⊤ : Submodule k (k × k)) := Submodule.mem_top
  rw [← h] at hmem
  exact one_ne_zero hmem

/-- Over any semiring $k$, the first-coordinate retraction `Submodule.fstKerSnd` onto the kernel of
`LinearMap.snd` on $k \times k$ satisfies `Submodule.IsRetractionSplitting`. -/
theorem isRetractionSplitting_fstKerSnd :
    (LinearMap.ker (LinearMap.snd k k k)).IsRetractionSplitting (fstKerSnd k) := by
  rw [isRetractionSplitting_iff]
  rintro ⟨⟨x, y⟩, hxy⟩
  apply Subtype.ext
  rw [coe_fstKerSnd_apply]
  exact Prod.ext rfl (LinearMap.mem_ker.mp hxy).symm

/-- Over a nontrivial semiring $k$, the zero $k$-linear map from $k \times k$ to the kernel of
`LinearMap.snd` does not satisfy `Submodule.IsRetractionSplitting`. -/
theorem not_isRetractionSplitting_zero_ker_snd [Nontrivial k] :
    ¬ (LinearMap.ker (LinearMap.snd k k k)).IsRetractionSplitting 0 := by
  rw [isRetractionSplitting_iff]
  intro h
  have h1 := h ⟨((1 : k), (0 : k)), rfl⟩
  have h1' : ((0 : k), (0 : k)) = ((1 : k), (0 : k)) := congrArg Subtype.val h1
  exact zero_ne_one (congrArg Prod.fst h1')

end ProdRetractionWitness

section SemiringRetractionExistentialWitnesses

variable {k : Type*} [Semiring k] [Nontrivial k]

/-- Over a nontrivial semiring $k$, there exist a nonzero proper submodule $U \le k \times k$ and a
$k$-linear map $r : k \times k \to_k U$ satisfying `Submodule.IsRetractionSplitting`. -/
theorem exists_isRetractionSplitting :
    ∃ (U : Submodule k (k × k)) (r : (k × k) →ₗ[k] U),
      U ≠ ⊥ ∧ U ≠ ⊤ ∧ U.IsRetractionSplitting r :=
  ⟨LinearMap.ker (LinearMap.snd k k k), fstKerSnd k, ker_snd_ne_bot k, ker_snd_ne_top k,
    isRetractionSplitting_fstKerSnd k⟩

/-- Over a nontrivial semiring $k$, there exist a nonzero proper submodule $U \le k \times k$ and a
$k$-linear map $r : k \times k \to_k U$ not satisfying `Submodule.IsRetractionSplitting`. -/
theorem exists_not_isRetractionSplitting :
    ∃ (U : Submodule k (k × k)) (r : (k × k) →ₗ[k] U),
      U ≠ ⊥ ∧ U ≠ ⊤ ∧ ¬ U.IsRetractionSplitting r :=
  ⟨LinearMap.ker (LinearMap.snd k k k), 0, ker_snd_ne_bot k, ker_snd_ne_top k,
    not_isRetractionSplitting_zero_ker_snd k⟩

end SemiringRetractionExistentialWitnesses

section BundledRetractionSplitting

variable {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]

/-- Over a semiring $k$, `Submodule.RetractionSplitting U` is the type of $k$-linear maps
$r : V \to_k U$ satisfying `Submodule.IsRetractionSplitting` for a submodule $U \le V$. -/
def RetractionSplitting (U : Submodule k V) : Type _ :=
  { r : V →ₗ[k] U // U.IsRetractionSplitting r }

/-- Function-like coercion from `Submodule.RetractionSplitting U` to functions $V \to U$. -/
instance instFunLikeRetractionSplitting {U : Submodule k V} :
    FunLike (RetractionSplitting U) V U where
  coe r := r.val
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

/-- $k$-linear map class instance on `Submodule.RetractionSplitting U` over a semiring $k$. -/
instance instLinearMapClassRetractionSplitting {U : Submodule k V} :
    LinearMapClass (RetractionSplitting U) k V U where
  map_add r := r.val.map_add
  map_smulₛₗ r := r.val.map_smul

/-- Over a semiring $k$, two elements of `Submodule.RetractionSplitting U` are equal if they agree
at every $v \in V$. -/
@[ext]
theorem RetractionSplitting.ext {U : Submodule k V} {r₁ r₂ : RetractionSplitting U}
    (h : ∀ v : V, r₁ v = r₂ v) :
    r₁ = r₂ :=
  DFunLike.ext r₁ r₂ h

/-- Constructs an element of `Submodule.RetractionSplitting U` from a $k$-linear map
$r : V \to_k U$ and a proof of `Submodule.IsRetractionSplitting`. -/
def RetractionSplitting.mk {U : Submodule k V} (r : V →ₗ[k] U)
    (hr : U.IsRetractionSplitting r) : RetractionSplitting U :=
  ⟨r, hr⟩

/-- Definitional characterization of `Submodule.RetractionSplitting.mk` as subtype pairing. -/
theorem RetractionSplitting.mk_def {U : Submodule k V} (r : V →ₗ[k] U)
    (hr : U.IsRetractionSplitting r) :
    RetractionSplitting.mk r hr = ⟨r, hr⟩ :=
  rfl

/-- Evaluating `Submodule.RetractionSplitting.mk` at $v \in V$ applies $r$ to $v$. -/
@[simp, grind =]
theorem RetractionSplitting.mk_apply {U : Submodule k V} (r : V →ₗ[k] U)
    (hr : U.IsRetractionSplitting r) (v : V) :
    RetractionSplitting.mk r hr v = r v :=
  rfl

/-- Coercing `Submodule.RetractionSplitting.mk` to a $k$-linear map $V \to_k U$ recovers $r$. -/
@[simp]
theorem RetractionSplitting.coe_mk {U : Submodule k V} (r : V →ₗ[k] U)
    (hr : U.IsRetractionSplitting r) :
    (RetractionSplitting.mk r hr : V →ₗ[k] U) = r :=
  rfl

/-- For any bundled splitting $r$ in `Submodule.RetractionSplitting U`, its coerced $k$-linear map
$V \to_k U$ satisfies `Submodule.IsRetractionSplitting`. -/
theorem RetractionSplitting.isRetractionSplitting {U : Submodule k V}
    (r : RetractionSplitting U) :
    U.IsRetractionSplitting (r : V →ₗ[k] U) :=
  r.property

/-- Composing a bundled splitting $r$ in `Submodule.RetractionSplitting U` with `Submodule.subtype`
yields `LinearMap.id` on $U$. -/
@[simp]
theorem RetractionSplitting.comp_subtype {U : Submodule k V} (r : RetractionSplitting U) :
    (r : V →ₗ[k] U) ∘ₗ U.subtype = LinearMap.id :=
  r.property

/-- Over a semiring $k$, evaluating a bundled splitting $r$ in `Submodule.RetractionSplitting U` at
the coercion of $x \in U$ to $V$ recovers $x$. -/
@[simp, grind =]
theorem RetractionSplitting.apply_coe {U : Submodule k V} (r : RetractionSplitting U) (x : U) :
    r (x : V) = x :=
  isRetractionSplitting_iff.mp r.isRetractionSplitting x

/-- Over a semiring $k$, evaluating a bundled splitting $r$ in `Submodule.RetractionSplitting U` at
an element $x \in V$ belonging to $U$ yields $\langle x, hx\rangle \in U$. -/
theorem RetractionSplitting.apply_mem {U : Submodule k V} (r : RetractionSplitting U) {x : V}
    (hx : x ∈ U) :
    r x = ⟨x, hx⟩ :=
  r.isRetractionSplitting.apply_mem hx

/-- Over a semiring $k$, every bundled splitting $r$ in `Submodule.RetractionSplitting U` is
surjective onto $U$. -/
theorem RetractionSplitting.surjective {U : Submodule k V} (r : RetractionSplitting U) :
    Function.Surjective r :=
  r.isRetractionSplitting.surjective

end BundledRetractionSplitting

section BundledProdRetractionWitness

variable (k : Type*) [Semiring k]

/-- Over any semiring $k$, `Submodule.fstKerSndSplitting` is the bundled retraction splitting in
`Submodule.RetractionSplitting` onto the kernel of `LinearMap.snd` on $k \times k$ sending $(x, y)$
to $(x, 0)$. -/
def fstKerSndSplitting : RetractionSplitting (LinearMap.ker (LinearMap.snd k k k)) :=
  RetractionSplitting.mk (fstKerSnd k) (isRetractionSplitting_fstKerSnd k)

/-- Definitional unfolding of `Submodule.fstKerSndSplitting` via `Submodule.RetractionSplitting.mk`
and `Submodule.fstKerSnd`. -/
theorem fstKerSndSplitting_def :
    fstKerSndSplitting k =
      RetractionSplitting.mk (fstKerSnd k) (isRetractionSplitting_fstKerSnd k) :=
  rfl

/-- Evaluating `Submodule.fstKerSndSplitting` at $p \in k \times k$ and coercing to $k \times k$
yields $(p_1, 0)$. -/
@[simp, grind =]
theorem coe_fstKerSndSplitting_apply (p : k × k) :
    (fstKerSndSplitting k p : k × k) = (p.1, 0) :=
  rfl

/-- Coercing `Submodule.fstKerSndSplitting` to a $k$-linear map recovers `Submodule.fstKerSnd`. -/
@[simp]
theorem coe_fstKerSndSplitting :
    (fstKerSndSplitting k : (k × k) →ₗ[k] LinearMap.ker (LinearMap.snd k k k)) = fstKerSnd k :=
  rfl

end BundledProdRetractionWitness

section SectionInducedRetractionsAndComplements

variable {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]

/-- Over a ring $k$, if $s : (V / U) \to_k V$ is a $k$-linear right inverse to `Submodule.mkQ`
satisfying $\pi_U \circ s = \mathrm{id}_{V / U}$, then $v - s(\pi_U(v)) \in U$ for every
$v \in V$. -/
theorem sub_apply_mkQ_mem_of_mkQ_comp_eq_id {U : Submodule k V} {s : (V ⧸ U) →ₗ[k] V}
    (hs : U.mkQ ∘ₗ s = LinearMap.id) (v : V) :
    v - s (U.mkQ v) ∈ U := by
  suffices h : v - s (U.mkQ v) ∈ LinearMap.ker U.mkQ by
    rwa [U.ker_mkQ] at h
  rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]

/-- Over a ring $k$, given a submodule $U \le V$ and any $k$-linear right inverse
$s : (V / U) \to_k V$ of `Submodule.mkQ`, `Submodule.retractionOfMkQRightInverse` is the induced
$k$-linear map $V \to_k U$ sending $v \in V$ to $v - s(\pi_U(v))$. -/
def retractionOfMkQRightInverse (U : Submodule k V) (s : (V ⧸ U) →ₗ[k] V)
    (hs : U.mkQ ∘ₗ s = LinearMap.id) : V →ₗ[k] U :=
  (LinearMap.id - s ∘ₗ U.mkQ).codRestrict U (sub_apply_mkQ_mem_of_mkQ_comp_eq_id hs)

/-- Definitional unfolding of `Submodule.retractionOfMkQRightInverse` as `LinearMap.codRestrict` of
`LinearMap.id - s ∘ₗ U.mkQ`. -/
theorem retractionOfMkQRightInverse_def (U : Submodule k V) (s : (V ⧸ U) →ₗ[k] V)
    (hs : U.mkQ ∘ₗ s = LinearMap.id) :
    U.retractionOfMkQRightInverse s hs =
      (LinearMap.id - s ∘ₗ U.mkQ).codRestrict U (sub_apply_mkQ_mem_of_mkQ_comp_eq_id hs) :=
  rfl

/-- Evaluating `Submodule.retractionOfMkQRightInverse` at $v \in V$ and coercing to $V$ yields
$v - s(\pi_U(v))$. -/
@[simp, grind =]
theorem coe_retractionOfMkQRightInverse_apply (U : Submodule k V) (s : (V ⧸ U) →ₗ[k] V)
    (hs : U.mkQ ∘ₗ s = LinearMap.id) (v : V) :
    (U.retractionOfMkQRightInverse s hs v : V) = v - s (U.mkQ v) :=
  rfl

/-- Over a ring $k$, for any $k$-linear right inverse $s : (V / U) \to_k V$ of `Submodule.mkQ`,
the induced map `Submodule.retractionOfMkQRightInverse` satisfies
`Submodule.IsRetractionSplitting`. -/
theorem isRetractionSplitting_retractionOfMkQRightInverse (U : Submodule k V)
    (s : (V ⧸ U) →ₗ[k] V) (hs : U.mkQ ∘ₗ s = LinearMap.id) :
    U.IsRetractionSplitting (U.retractionOfMkQRightInverse s hs) := by
  rw [isRetractionSplitting_iff]
  intro x
  apply Subtype.ext
  rw [coe_retractionOfMkQRightInverse_apply, mkQ_apply,
      (Quotient.mk_eq_zero U).mpr x.property, map_zero,
    sub_zero]

/-- Over a ring $k$, for any $k$-linear right inverse $s : (V / U) \to_k V$ of `Submodule.mkQ`,
the kernel of `Submodule.retractionOfMkQRightInverse` equals $\mathrm{im}(s)$ (`LinearMap.range`).
-/
@[simp, grind =]
theorem ker_retractionOfMkQRightInverse (U : Submodule k V) (s : (V ⧸ U) →ₗ[k] V)
    (hs : U.mkQ ∘ₗ s = LinearMap.id) :
    LinearMap.ker (U.retractionOfMkQRightInverse s hs) = LinearMap.range s := by
  ext v
  simp only [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero,
    coe_retractionOfMkQRightInverse_apply, sub_eq_zero, LinearMap.mem_range]
  refine ⟨fun hv ↦ ⟨U.mkQ v, hv.symm⟩, ?_⟩
  rintro ⟨q, rfl⟩
  have hq : U.mkQ (s q) = q := DFunLike.congr_fun hs q
  rw [hq]

/-- Over a ring $k$, if $r : V \to_k U$ satisfies `Submodule.IsRetractionSplitting`, then $U$ and
$\ker(r)$ are complementary submodules (`IsCompl`) in $V$. -/
theorem IsRetractionSplitting.isCompl_ker {U : Submodule k V} {r : V →ₗ[k] U}
    (hr : U.IsRetractionSplitting r) :
    IsCompl U (LinearMap.ker r) :=
  LinearMap.isCompl_of_proj (isRetractionSplitting_iff.mp hr)

/-- Over a ring $k$, for any bundled splitting $r$ in `Submodule.RetractionSplitting U`, $U$ and
$\ker(r)$ are complementary submodules (`IsCompl`) in $V$. -/
theorem RetractionSplitting.isCompl_ker {U : Submodule k V} (r : RetractionSplitting U) :
    IsCompl U (LinearMap.ker (r : V →ₗ[k] U)) :=
  r.isRetractionSplitting.isCompl_ker

/-- Over a ring $k$, for any $k$-linear right inverse $s : (V / U) \to_k V$ of `Submodule.mkQ`,
the submodule $U$ and $\mathrm{im}(s)$ (`LinearMap.range`) are complementary submodules (`IsCompl`)
in $V$. -/
theorem isCompl_range_of_mkQ_comp_eq_id {U : Submodule k V} {s : (V ⧸ U) →ₗ[k] V}
    (hs : U.mkQ ∘ₗ s = LinearMap.id) :
    IsCompl U (LinearMap.range s) := by
  rw [← U.ker_retractionOfMkQRightInverse s hs]
  exact (U.isRetractionSplitting_retractionOfMkQRightInverse s hs).isCompl_ker

/-- Over a ring $k$, for any $k$-linear right inverse $s : (V / U) \to_k V$ of `Submodule.mkQ`,
the intersection $U \cap \mathrm{im}(s)$ is trivial (`⊥`). -/
theorem inf_range_eq_bot_of_mkQ_comp_eq_id {U : Submodule k V} {s : (V ⧸ U) →ₗ[k] V}
    (hs : U.mkQ ∘ₗ s = LinearMap.id) :
    U ⊓ LinearMap.range s = ⊥ :=
  (isCompl_range_of_mkQ_comp_eq_id hs).inf_eq_bot

/-- Over a ring $k$, for any $k$-linear right inverse $s : (V / U) \to_k V$ of `Submodule.mkQ`,
the sum $U + \mathrm{im}(s)$ spans the ambient module (`⊤`). -/
theorem sup_range_eq_top_of_mkQ_comp_eq_id {U : Submodule k V} {s : (V ⧸ U) →ₗ[k] V}
    (hs : U.mkQ ∘ₗ s = LinearMap.id) :
    U ⊔ LinearMap.range s = ⊤ :=
  (isCompl_range_of_mkQ_comp_eq_id hs).sup_eq_top

/-- Over a ring $k$, `Submodule.retractionSplittingEquivIsCompl` is the canonical bijection between
bundled retraction splittings `Submodule.RetractionSplitting U` and direct-sum complement
submodules `{ W : Submodule k V // IsCompl U W }`, sending $r$ to $\ker(r)$ and $W$ to
`Submodule.projectionOnto`. -/
noncomputable def retractionSplittingEquivIsCompl (U : Submodule k V) :
    RetractionSplitting U ≃ { W : Submodule k V // IsCompl U W } :=
  (Equiv.subtypeEquivRight fun _ ↦ isRetractionSplitting_iff).trans U.isComplEquivProj.symm

/-- Definitional characterization of `Submodule.retractionSplittingEquivIsCompl` via
`Submodule.isComplEquivProj`. -/
theorem retractionSplittingEquivIsCompl_def (U : Submodule k V) :
    U.retractionSplittingEquivIsCompl =
      ((Equiv.subtypeEquivRight fun _ ↦ isRetractionSplitting_iff).trans
        U.isComplEquivProj.symm) :=
  rfl

/-- Applying `Submodule.retractionSplittingEquivIsCompl` to $r$ yields $\ker(r)$ paired with
`Submodule.RetractionSplitting.isCompl_ker`. -/
theorem retractionSplittingEquivIsCompl_apply (U : Submodule k V) (r : RetractionSplitting U) :
    U.retractionSplittingEquivIsCompl r = ⟨LinearMap.ker (r : V →ₗ[k] U), r.isCompl_ker⟩ :=
  rfl

/-- Coercing `Submodule.retractionSplittingEquivIsCompl` at $r$ to `Submodule k V` yields
$\ker(r)$. -/
@[simp, grind =]
theorem coe_retractionSplittingEquivIsCompl_apply (U : Submodule k V)
    (r : RetractionSplitting U) :
    (U.retractionSplittingEquivIsCompl r : Submodule k V) = LinearMap.ker (r : V →ₗ[k] U) :=
  rfl

/-- Evaluating the inverse of `Submodule.retractionSplittingEquivIsCompl` at a complement $W$ and a
vector $v \in V$ applies `Submodule.projectionOnto`. -/
@[simp, grind =]
theorem retractionSplittingEquivIsCompl_symm_apply (U : Submodule k V)
    (W : { W : Submodule k V // IsCompl U W }) (v : V) :
    U.retractionSplittingEquivIsCompl.symm W v = U.projectionOnto W.val W.property v :=
  rfl

/-- Coercing the inverse of `Submodule.retractionSplittingEquivIsCompl` at a complement $W$ to a
$k$-linear map $V \to_k U$ recovers `Submodule.projectionOnto`. -/
@[simp]
theorem coe_retractionSplittingEquivIsCompl_symm_apply (U : Submodule k V)
    (W : { W : Submodule k V // IsCompl U W }) :
    (U.retractionSplittingEquivIsCompl.symm W : V →ₗ[k] U) = U.projectionOnto W.val W.property :=
  rfl

/-- Over a ring $k$, given a submodule $U \le V$ and any $k$-linear right inverse
$s : (V / U) \to_k V$ of `Submodule.mkQ`, `Submodule.retractionSplittingOfMkQRightInverse` is the
bundled element of `Submodule.RetractionSplitting U` sending $v \in V$ to $v - s(\pi_U(v))$. -/
def retractionSplittingOfMkQRightInverse (U : Submodule k V) (s : (V ⧸ U) →ₗ[k] V)
    (hs : U.mkQ ∘ₗ s = LinearMap.id) : RetractionSplitting U :=
  RetractionSplitting.mk (U.retractionOfMkQRightInverse s hs)
    (U.isRetractionSplitting_retractionOfMkQRightInverse s hs)

/-- Definitional unfolding of `Submodule.retractionSplittingOfMkQRightInverse` via
`Submodule.RetractionSplitting.mk` and `Submodule.retractionOfMkQRightInverse`. -/
theorem retractionSplittingOfMkQRightInverse_def (U : Submodule k V) (s : (V ⧸ U) →ₗ[k] V)
    (hs : U.mkQ ∘ₗ s = LinearMap.id) :
    U.retractionSplittingOfMkQRightInverse s hs =
      RetractionSplitting.mk (U.retractionOfMkQRightInverse s hs)
        (U.isRetractionSplitting_retractionOfMkQRightInverse s hs) :=
  rfl

/-- Evaluating `Submodule.retractionSplittingOfMkQRightInverse` at $v \in V$ and coercing to $V$
yields $v - s(\pi_U(v))$. -/
@[simp, grind =]
theorem coe_retractionSplittingOfMkQRightInverse_apply (U : Submodule k V) (s : (V ⧸ U) →ₗ[k] V)
    (hs : U.mkQ ∘ₗ s = LinearMap.id) (v : V) :
    (U.retractionSplittingOfMkQRightInverse s hs v : V) = v - s (U.mkQ v) :=
  rfl

/-- Coercing `Submodule.retractionSplittingOfMkQRightInverse` to a $k$-linear map $V \to_k U$
yields `Submodule.retractionOfMkQRightInverse`. -/
@[simp]
theorem coe_retractionSplittingOfMkQRightInverse (U : Submodule k V) (s : (V ⧸ U) →ₗ[k] V)
    (hs : U.mkQ ∘ₗ s = LinearMap.id) :
    (U.retractionSplittingOfMkQRightInverse s hs : V →ₗ[k] U) =
      U.retractionOfMkQRightInverse s hs :=
  rfl

end SectionInducedRetractionsAndComplements

section ProjectiveQuotientRetraction

variable {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
variable (U : Submodule k V) [Module.Projective k (V ⧸ U)]

/-- Over a ring $k$, for any submodule $U \le V$ whose quotient $V / U$ satisfies
`Module.Projective`, the difference $v - s_U(\pi_U(v))$ formed with `Submodule.mkQSection` and
`Submodule.mkQ` lies in $U$ for every $v \in V$. -/
theorem sub_mkQSection_apply_mem (v : V) :
    v - U.mkQSection (U.mkQ v) ∈ U :=
  sub_apply_mkQ_mem_of_mkQ_comp_eq_id U.mkQ_comp_mkQSection v

/-- Over a ring $k$, any submodule $U \le V$ whose quotient $V / U$ satisfies `Module.Projective`
admits a canonical bundled retraction splitting `Submodule.mkQRetractionSplitting` in
`Submodule.RetractionSplitting U` induced by `Submodule.mkQSection`. -/
noncomputable def mkQRetractionSplitting : RetractionSplitting U :=
  U.retractionSplittingOfMkQRightInverse U.mkQSection U.mkQ_comp_mkQSection

/-- Definitional unfolding of `Submodule.mkQRetractionSplitting` via
`Submodule.retractionSplittingOfMkQRightInverse` and `Submodule.mkQSection`. -/
theorem mkQRetractionSplitting_def :
    U.mkQRetractionSplitting =
      U.retractionSplittingOfMkQRightInverse U.mkQSection U.mkQ_comp_mkQSection :=
  rfl

/-- Evaluating `Submodule.mkQRetractionSplitting` at $v \in V$ and coercing to $V$ yields
$v - s_U(\pi_U(v))$. -/
@[simp, grind =]
theorem coe_mkQRetractionSplitting_apply (v : V) :
    (U.mkQRetractionSplitting v : V) = v - U.mkQSection (U.mkQ v) :=
  rfl

/-- Over a ring $k$, when $V / U$ satisfies `Module.Projective`, the kernel of
`Submodule.mkQRetractionSplitting` equals $\mathrm{im}(s_U)$ (`Submodule.mkQSection`). -/
@[simp, grind =]
theorem ker_mkQRetractionSplitting :
    LinearMap.ker (U.mkQRetractionSplitting : V →ₗ[k] U) = LinearMap.range U.mkQSection :=
  U.ker_retractionOfMkQRightInverse U.mkQSection U.mkQ_comp_mkQSection

/-- Over a ring $k$, when $V / U$ satisfies `Module.Projective`, the submodule $U$ and the range of
`Submodule.mkQSection` are complementary submodules (`IsCompl`) in $V$. -/
theorem isCompl_range_mkQSection :
    IsCompl U (LinearMap.range U.mkQSection) :=
  isCompl_range_of_mkQ_comp_eq_id U.mkQ_comp_mkQSection

/-- Over a ring $k$, when $V / U$ satisfies `Module.Projective`, the intersection of $U$ with the
range of `Submodule.mkQSection` is trivial (`⊥`). -/
@[simp]
theorem inf_range_mkQSection_eq_bot :
    U ⊓ LinearMap.range U.mkQSection = ⊥ :=
  inf_range_eq_bot_of_mkQ_comp_eq_id U.mkQ_comp_mkQSection

/-- Over a ring $k$, when $V / U$ satisfies `Module.Projective`, the sum of $U$ and the range of
`Submodule.mkQSection` spans $V$ (`⊤`). -/
@[simp]
theorem sup_range_mkQSection_eq_top :
    U ⊔ LinearMap.range U.mkQSection = ⊤ :=
  sup_range_eq_top_of_mkQ_comp_eq_id U.mkQ_comp_mkQSection

end ProjectiveQuotientRetraction

section AffineSplittingEquiv

variable {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]

/-- Over a ring $k$, if $r : V \to_k U$ satisfies `Submodule.IsRetractionSplitting` and
$\varphi : (V / U) \to_k U$ is $k$-linear, then $r + \varphi \circ \pi_U$ also satisfies
`Submodule.IsRetractionSplitting`. -/
theorem isRetractionSplitting_add_comp_mkQ {U : Submodule k V} {r : V →ₗ[k] U}
    (hr : U.IsRetractionSplitting r) (φ : (V ⧸ U) →ₗ[k] U) :
    U.IsRetractionSplitting (r + φ ∘ₗ U.mkQ) := by
  rw [isRetractionSplitting_iff]
  intro x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, mkQ_apply,
    (Quotient.mk_eq_zero U).mpr x.property, map_zero, add_zero, isRetractionSplitting_iff.mp hr x]

/-- Over a ring $k$, for any two $k$-linear maps $r, r_0 : V \to_k U$ satisfying
`Submodule.IsRetractionSplitting`, the submodule $U$ is contained in $\ker(r - r_0)$. -/
theorem le_ker_sub_of_isRetractionSplitting {U : Submodule k V} {r r₀ : V →ₗ[k] U}
    (hr : U.IsRetractionSplitting r) (hr₀ : U.IsRetractionSplitting r₀) :
    U ≤ LinearMap.ker (r - r₀) := by
  intro x hx
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, hr.apply_mem hx, hr₀.apply_mem hx, sub_self]

/-- Over a ring $k$, given a basepoint splitting $r_0$ in `Submodule.RetractionSplitting U` and a
$k$-linear map $\varphi : (V / U) \to_k U$, lifting $(r_0 + \varphi \circ \pi_U) - r_0$ along
`Submodule.mkQ` via `Submodule.liftQ` recovers $\varphi$. -/
theorem liftQ_add_comp_mkQ_sub_left {U : Submodule k V} (r₀ : RetractionSplitting U)
    (φ : (V ⧸ U) →ₗ[k] U) :
    U.liftQ (((r₀ : V →ₗ[k] U) + φ ∘ₗ U.mkQ) - (r₀ : V →ₗ[k] U))
      (le_ker_sub_of_isRetractionSplitting
        (isRetractionSplitting_add_comp_mkQ r₀.isRetractionSplitting φ)
        r₀.isRetractionSplitting) = φ := by
  ext x
  simp only [add_sub_cancel_left, liftQ_apply, LinearMap.comp_apply, mkQ_apply]

/-- Over a ring $k$, given splittings $r_0$ and $r$ in `Submodule.RetractionSplitting U`, adding
the quotient lift (`Submodule.liftQ`) of $r - r_0$ precomposed with `Submodule.mkQ` to $r_0$
recovers $r$. -/
theorem add_liftQ_sub_comp_mkQ {U : Submodule k V} (r₀ r : RetractionSplitting U) :
    RetractionSplitting.mk ((r₀ : V →ₗ[k] U) +
        U.liftQ ((r : V →ₗ[k] U) - (r₀ : V →ₗ[k] U))
          (le_ker_sub_of_isRetractionSplitting r.isRetractionSplitting
            r₀.isRetractionSplitting) ∘ₗ U.mkQ)
      (isRetractionSplitting_add_comp_mkQ r₀.isRetractionSplitting _) = r := by
  ext v
  simp only [RetractionSplitting.mk_apply, LinearMap.add_apply, LinearMap.coe_ofClass,
    LinearMap.comp_apply, mkQ_apply, liftQ_apply, LinearMap.sub_apply, add_sub_cancel]

/-- Over a ring $k$, given a basepoint splitting $r_0$ in `Submodule.RetractionSplitting U`,
`Submodule.splittingEquivHom` is the canonical bijection between $(V / U) \to_k U$ and
`Submodule.RetractionSplitting U` sending $\varphi$ to $r_0 + \varphi \circ \pi_U$ and $r$ to the
quotient lift (`Submodule.liftQ`) of $r - r_0$. -/
def splittingEquivHom {U : Submodule k V} (r₀ : RetractionSplitting U) :
    ((V ⧸ U) →ₗ[k] U) ≃ RetractionSplitting U where
  toFun φ := RetractionSplitting.mk ((r₀ : V →ₗ[k] U) + φ ∘ₗ U.mkQ)
    (isRetractionSplitting_add_comp_mkQ r₀.isRetractionSplitting φ)
  invFun r := U.liftQ ((r : V →ₗ[k] U) - (r₀ : V →ₗ[k] U))
    (le_ker_sub_of_isRetractionSplitting r.isRetractionSplitting r₀.isRetractionSplitting)
  left_inv := liftQ_add_comp_mkQ_sub_left r₀
  right_inv := add_liftQ_sub_comp_mkQ r₀

/-- Definitional unfolding of `Submodule.splittingEquivHom` in terms of
`Submodule.RetractionSplitting.mk` and `Submodule.liftQ`. -/
theorem splittingEquivHom_def {U : Submodule k V} (r₀ : RetractionSplitting U) :
    splittingEquivHom r₀ =
      { toFun := fun φ ↦ RetractionSplitting.mk ((r₀ : V →ₗ[k] U) + φ ∘ₗ U.mkQ)
          (isRetractionSplitting_add_comp_mkQ r₀.isRetractionSplitting φ)
        invFun := fun r ↦ U.liftQ ((r : V →ₗ[k] U) - (r₀ : V →ₗ[k] U))
          (le_ker_sub_of_isRetractionSplitting r.isRetractionSplitting r₀.isRetractionSplitting)
        left_inv := liftQ_add_comp_mkQ_sub_left r₀
        right_inv := add_liftQ_sub_comp_mkQ r₀ } :=
  rfl

/-- Evaluating `Submodule.splittingEquivHom` at $\varphi : (V / U) \to_k U$ and $v \in V$ yields
$r_0(v) + \varphi(\pi_U(v))$. -/
@[simp, grind =]
theorem splittingEquivHom_apply {U : Submodule k V} (r₀ : RetractionSplitting U)
    (φ : (V ⧸ U) →ₗ[k] U) (v : V) :
    splittingEquivHom r₀ φ v = r₀ v + φ (U.mkQ v) :=
  rfl

/-- Coercing `Submodule.splittingEquivHom` at $\varphi : (V / U) \to_k U$ to a $k$-linear map
$V \to_k U$ yields $r_0 + \varphi \circ \pi_U$. -/
@[simp]
theorem coe_splittingEquivHom {U : Submodule k V} (r₀ : RetractionSplitting U)
    (φ : (V ⧸ U) →ₗ[k] U) :
    (splittingEquivHom r₀ φ : V →ₗ[k] U) = (r₀ : V →ₗ[k] U) + φ ∘ₗ U.mkQ :=
  rfl

/-- Applying the inverse of `Submodule.splittingEquivHom` to a splitting $r$ equals the quotient
lift (`Submodule.liftQ`) of $r - r_0$. -/
theorem splittingEquivHom_symm_apply {U : Submodule k V} (r₀ r : RetractionSplitting U) :
    (splittingEquivHom r₀).symm r =
      U.liftQ ((r : V →ₗ[k] U) - (r₀ : V →ₗ[k] U))
        (le_ker_sub_of_isRetractionSplitting r.isRetractionSplitting r₀.isRetractionSplitting) :=
  rfl

/-- Evaluating the inverse of `Submodule.splittingEquivHom` at $r$ on the quotient class of
$v \in V$ via `Submodule.Quotient.mk` yields $r(v) - r_0(v)$. -/
@[simp, grind =]
theorem splittingEquivHom_symm_apply_mk {U : Submodule k V} (r₀ r : RetractionSplitting U)
    (v : V) :
    (splittingEquivHom r₀).symm r (Submodule.Quotient.mk v) = r v - r₀ v :=
  rfl

/-- Evaluating the inverse of `Submodule.splittingEquivHom` at $r$ on $\pi_U(v)$ (`Submodule.mkQ`)
yields $r(v) - r_0(v)$ for every $v \in V$. -/
@[grind =]
theorem splittingEquivHom_symm_apply_mkQ {U : Submodule k V} (r₀ r : RetractionSplitting U)
    (v : V) :
    (splittingEquivHom r₀).symm r (U.mkQ v) = r v - r₀ v :=
  rfl

/-- Over a ring $k$, given splittings $r_0$ and $r$ in `Submodule.RetractionSplitting U`, a
$k$-linear map $\varphi : (V / U) \to_k U$ satisfies $\varphi \circ \pi_U = r - r_0$ if and only
if $\varphi$ equals the inverse of `Submodule.splittingEquivHom` at $r_0$ applied to $r$. -/
theorem comp_mkQ_eq_sub_iff {U : Submodule k V} (r₀ r : RetractionSplitting U)
    (φ : (V ⧸ U) →ₗ[k] U) :
    φ ∘ₗ U.mkQ = (r : V →ₗ[k] U) - (r₀ : V →ₗ[k] U) ↔ φ = (splittingEquivHom r₀).symm r := by
  constructor
  · intro h
    apply U.linearMap_qext
    rw [h]
    exact LinearMap.ext fun v ↦ (splittingEquivHom_symm_apply_mkQ r₀ r v).symm
  · rintro rfl
    exact LinearMap.ext (splittingEquivHom_symm_apply_mkQ r₀ r)

/-- Over a ring $k$, given splittings $r_0$ and $r$ in `Submodule.RetractionSplitting U`, a
$k$-linear map $\varphi : (V / U) \to_k U$ equals the inverse of `Submodule.splittingEquivHom` at
$r_0$ applied to $r$ if and only if $\varphi(\pi_U(v)) = r(v) - r_0(v)$ for every $v \in V$. -/
theorem eq_splittingEquivHom_symm_iff {U : Submodule k V} (r₀ r : RetractionSplitting U)
    (φ : (V ⧸ U) →ₗ[k] U) :
    φ = (splittingEquivHom r₀).symm r ↔ ∀ v : V, φ (U.mkQ v) = r v - r₀ v := by
  rw [← comp_mkQ_eq_sub_iff, LinearMap.ext_iff]
  rfl

/-- Over a ring $k$, for any splittings $r_0$ and $r$ in `Submodule.RetractionSplitting U`, there
exists a unique $k$-linear map $\varphi : (V / U) \to_k U$ satisfying
$\varphi \circ \pi_U = r - r_0$. -/
theorem existsUnique_comp_mkQ_eq_sub {U : Submodule k V} (r₀ r : RetractionSplitting U) :
    ∃! φ : (V ⧸ U) →ₗ[k] U, φ ∘ₗ U.mkQ = (r : V →ₗ[k] U) - (r₀ : V →ₗ[k] U) :=
  ⟨(splittingEquivHom r₀).symm r, (comp_mkQ_eq_sub_iff r₀ r _).mpr rfl,
    fun _ hφ ↦ (comp_mkQ_eq_sub_iff r₀ r _).mp hφ⟩

/-- Over a ring $k$, for any two $k$-linear maps $r, r_0 : V \to_k U$ satisfying
`Submodule.IsRetractionSplitting`, there exists a unique $k$-linear map
$\varphi : (V / U) \to_k U$ such that $\varphi(\pi_U(v)) = r(v) - r_0(v)$ for every $v \in V$. -/
theorem existsUnique_apply_mkQ_eq_sub_of_isRetractionSplitting {U : Submodule k V}
    {r r₀ : V →ₗ[k] U} (hr : U.IsRetractionSplitting r) (hr₀ : U.IsRetractionSplitting r₀) :
    ∃! φ : (V ⧸ U) →ₗ[k] U, ∀ v : V, φ (U.mkQ v) = r v - r₀ v :=
  ⟨(splittingEquivHom (RetractionSplitting.mk r₀ hr₀)).symm (RetractionSplitting.mk r hr),
    (eq_splittingEquivHom_symm_iff (RetractionSplitting.mk r₀ hr₀)
      (RetractionSplitting.mk r hr) _).mp rfl,
    fun _ hφ ↦ (eq_splittingEquivHom_symm_iff (RetractionSplitting.mk r₀ hr₀)
      (RetractionSplitting.mk r hr) _).mpr hφ⟩

/-- Applying `Submodule.splittingEquivHom` at basepoint $r_0$ to the zero homomorphism returns
$r_0$. -/
@[simp, grind =]
theorem splittingEquivHom_zero {U : Submodule k V} (r₀ : RetractionSplitting U) :
    splittingEquivHom r₀ 0 = r₀ := by
  ext v
  simp only [splittingEquivHom_apply, LinearMap.zero_apply, add_zero]

/-- Applying the inverse of `Submodule.splittingEquivHom` to its basepoint $r_0$ yields the zero
homomorphism. -/
@[simp, grind =]
theorem splittingEquivHom_symm_self {U : Submodule k V} (r₀ : RetractionSplitting U) :
    (splittingEquivHom r₀).symm r₀ = 0 :=
  (splittingEquivHom r₀).symm_apply_eq.mpr (splittingEquivHom_zero r₀).symm

end AffineSplittingEquiv

section PiAffineSplittingEquiv

variable {k : Type*} [Ring k] {J : Type*} {V : J → Type*} [∀ j, AddCommGroup (V j)]
  [∀ j, Module k (V j)] {U : ∀ j, Submodule k (V j)}

/-- Over a ring $k$, given an indexed family of submodules $(U_j)_{j \in J}$ with basepoint
splittings $r_0 = (r_{0, j})_{j \in J}$, `Submodule.piSplittingEquivPiHom` is the canonical
bijection between $\prod_{j \in J} ((V_j / U_j) \to_k U_j)$ and
$\prod_{j \in J} \mathrm{Split}_k(U_j, V_j)$ applying `Submodule.splittingEquivHom` in each
coordinate. -/
def piSplittingEquivPiHom (r₀ : ∀ j, RetractionSplitting (U j)) :
    (∀ j : J, (V j ⧸ U j) →ₗ[k] U j) ≃ ∀ j : J, RetractionSplitting (U j) :=
  Equiv.piCongrRight fun j ↦ splittingEquivHom (r₀ j)

/-- Definitional unfolding of `Submodule.piSplittingEquivPiHom` via `Equiv.piCongrRight` and
`Submodule.splittingEquivHom`. -/
theorem piSplittingEquivPiHom_def (r₀ : ∀ j, RetractionSplitting (U j)) :
    piSplittingEquivPiHom r₀ = Equiv.piCongrRight fun j ↦ splittingEquivHom (r₀ j) :=
  rfl

/-- Evaluating `Submodule.piSplittingEquivPiHom` at index $j \in J$ applies
`Submodule.splittingEquivHom` at $j$ to $\varphi_j$. -/
@[simp, grind =]
theorem piSplittingEquivPiHom_apply (r₀ : ∀ j, RetractionSplitting (U j))
    (φ : ∀ j : J, (V j ⧸ U j) →ₗ[k] U j) (j : J) :
    piSplittingEquivPiHom r₀ φ j = splittingEquivHom (r₀ j) (φ j) :=
  rfl

/-- Evaluating the inverse of `Submodule.piSplittingEquivPiHom` at index $j \in J$ applies the
inverse of `Submodule.splittingEquivHom` at $j$ to $r_j$. -/
@[simp, grind =]
theorem piSplittingEquivPiHom_symm_apply (r₀ : ∀ j, RetractionSplitting (U j))
    (r : ∀ j : J, RetractionSplitting (U j)) (j : J) :
    (piSplittingEquivPiHom r₀).symm r j = (splittingEquivHom (r₀ j)).symm (r j) :=
  rfl

/-- Applying `Submodule.piSplittingEquivPiHom` to the zero family returns the basepoint family
$r_0$. -/
@[simp, grind =]
theorem piSplittingEquivPiHom_zero (r₀ : ∀ j, RetractionSplitting (U j)) :
    piSplittingEquivPiHom r₀ 0 = r₀ := by
  ext j v
  simp only [piSplittingEquivPiHom_apply, Pi.zero_apply, splittingEquivHom_zero]

/-- Applying the inverse of `Submodule.piSplittingEquivPiHom` to its basepoint family $r_0$ yields
the zero family. -/
@[simp, grind =]
theorem piSplittingEquivPiHom_symm_self (r₀ : ∀ j, RetractionSplitting (U j)) :
    (piSplittingEquivPiHom r₀).symm r₀ = 0 :=
  (piSplittingEquivPiHom r₀).symm_apply_eq.mpr (piSplittingEquivPiHom_zero r₀).symm

end PiAffineSplittingEquiv

end Submodule
