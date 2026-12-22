module

public import PaperLib.Algebra.LeftBrace.Ideal
public import PaperLib.Algebra.LeftBrace.Retraction

/-!
# Rump's Cycle Set Bridge, Functoriality, and Retraction--Socle Isomorphism

This module unites the algebraic theory of left braces (`LeftBrace`) with the combinatorial
Yang--Baxter and cycle set theory (`YangBaxter`, `YangBaxter.CycleSet`). Every left brace $A$
carries Rump's canonical non-degenerate cycle set structure with left multiplications
$\sigma_a(b) = \lambda_{a^{-1}}(b)$ and explicit bijective squaring map $T(a) = -a^{-1}$, inducing
an involutive non-degenerate set-theoretic Yang--Baxter solution
$r_A(a, b) = (\lambda_a(b), \lambda_{(\lambda_a(b))^{-1}}(a))$ that factorizes brace
multiplication and characterizes triviality of $A$. Left brace homomorphisms and isomorphisms act
functorially on canonical cycle sets, and the Etingof--Schedler--Soloviev retraction
$\mathrm{Ret}(A)$ is canonically isomorphic as a cycle set to the socle quotient left brace
$A / \mathrm{socle}(A)_{\mathrm{add}}$. Finally, we establish concrete cycle set, Yang--Baxter, and
retraction witnesses on `ZMod4LeftBrace`.

## Main declarations

- `LeftBrace.sigmaPerm`, `LeftBrace.instCycleSet`, `LeftBrace.sqMap_eq_neg_inv`,
  `LeftBrace.sqMapPerm`, `LeftBrace.instIsNondegenerateCycleSet`,
  `LeftBrace.toNondegenerateCycleSet`: Rump's canonical non-degenerate cycle set on a left brace $A$
  of arbitrary cardinality.
- `LeftBrace.toInvolutiveNondegenerateYBESolution`, `LeftBrace.toYBE_eq`,
  `LeftBrace.mul_eq_lambda_mul_ybeRight`, `LeftBrace.ybeRight_toYBE_eq_inv_mul`,
  `LeftBrace.isTrivial_iff_forall_sigma_eq`, `LeftBrace.isTrivial_iff_toYBE_eq_swap`,
  `LeftBrace.isTrivial_tfae`: induced Yang--Baxter solution, multiplicative factorization, and
  triviality equivalences.
- `LeftBraceHom.toCycleSetHom`, `LeftBraceHom.map_toYBE`, `LeftBraceEquiv.toCycleSetEquiv`:
  functoriality of the canonical cycle set and Yang--Baxter constructions.
- `LeftBrace.retractSetoid_rel_iff_inv_mul_mem_socle`, `LeftBrace.retractSetoid_eq_leftRel_socle`,
  `LeftBrace.retractSetoid_eq_addLeftRel_socle`, `LeftBrace.retEquivQuotientSocle`,
  `LeftBrace.retCycleSetEquivQuotientSocle`: canonical cycle set isomorphism
  $\mathrm{Ret}(A) \simeq A / \mathrm{socle}(A)_{\mathrm{add}}$.
- `ZMod4LeftBrace.sigma_apply_val`, `ZMod4LeftBrace.toYBE_ne_swap`,
  `ZMod4LeftBrace.retractSetoid_ne_bot`, `ZMod4LeftBrace.retractSetoid_ne_top`,
  `ZMod4LeftBrace.not_isSimple_cycleSet`, `LeftBrace.exists_nontrivial_leftBrace_nonSwap_ybe`:
  concrete four-element witnesses.

## References

* Valeriy Bardakov, Mahender Singh, *A Wells type exact sequence for non-degenerate unitary
  solutions of the Yang--Baxter equation*, arXiv:2102.12709 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

section CanonicalCycleSet

namespace LeftBrace

variable {A : Type*} [LeftBrace A]

/-- Rump's cycle set permutation $\sigma_a = \lambda_a^{-1} = \lambda_{a^{-1}} \in \mathrm{Sym}(A)$
associated to an element $a$ of a left brace $A$. -/
def sigmaPerm (a : A) : Equiv.Perm A := (lambdaAddEquiv a).symm.toEquiv

/-- Definitional equality for `LeftBrace.sigmaPerm`. -/
theorem sigmaPerm_def (a : A) : sigmaPerm a = (lambdaAddEquiv a).symm.toEquiv := rfl

@[simp, grind =]
theorem sigmaPerm_apply (a b : A) : sigmaPerm a b = lambda a⁻¹ b := rfl

@[simp, grind =]
theorem sigmaPerm_symm_apply (a b : A) : (sigmaPerm a).symm b = lambda a b := rfl

/-- In any left brace $A$, $a \cdot \sigma_a(b) = b \cdot \sigma_b(a)$ for all $a, b \in A$. -/
theorem mul_sigmaPerm (a b : A) : a * sigmaPerm a b = b * sigmaPerm b a := by
  rw [sigmaPerm_apply, sigmaPerm_apply, ← add_eq_mul_lambda_inv, ← add_eq_mul_lambda_inv, add_comm]

/-- In any left brace $A$, $(\sigma_a(b))^{-1} \cdot a^{-1} = (\sigma_b(a))^{-1} \cdot b^{-1}$ in
$(A, \cdot)$ for all $a, b \in A$. -/
theorem sigmaPerm_inv_mul_inv (a b : A) :
    (sigmaPerm a b)⁻¹ * a⁻¹ = (sigmaPerm b a)⁻¹ * b⁻¹ := by
  rw [← mul_inv_rev, ← mul_inv_rev, mul_sigmaPerm]

/-- Rump's cycle identity $\sigma_{\sigma_a(b)}(\sigma_a(c)) = \sigma_{\sigma_b(a)}(\sigma_b(c))$
for the inverse-$\lambda$ permutations of a left brace $A$. -/
theorem cycle_eq_sigmaPerm (a b c : A) :
    sigmaPerm (sigmaPerm a b) (sigmaPerm a c) = sigmaPerm (sigmaPerm b a) (sigmaPerm b c) := by
  calc
    sigmaPerm (sigmaPerm a b) (sigmaPerm a c) = lambda (sigmaPerm a b)⁻¹ (lambda a⁻¹ c) := rfl
    _ = lambda ((sigmaPerm a b)⁻¹ * a⁻¹) c := (lambda_mul_apply _ _ _).symm
    _ = lambda ((sigmaPerm b a)⁻¹ * b⁻¹) c := by rw [sigmaPerm_inv_mul_inv]
    _ = sigmaPerm (sigmaPerm b a) (sigmaPerm b c) := lambda_mul_apply _ _ _

/-- Every left brace $A$ carries a canonical cycle set structure with left multiplications
$\sigma_a(b) = \lambda_{a^{-1}}(b)$. -/
instance instCycleSet : YangBaxter.CycleSet A where
  sigma := sigmaPerm
  cycle_eq := cycle_eq_sigmaPerm

@[simp, grind =]
theorem sigma_apply (a b : A) : YangBaxter.CycleSet.sigma a b = lambda a⁻¹ b := rfl

@[simp, grind =]
theorem sigma_symm_apply (a b : A) : (YangBaxter.CycleSet.sigma a).symm b = lambda a b := rfl

/-- On any left brace $A$, the squaring map $T(a) = \sigma_a(a)$ of its canonical cycle set equals
$-(a^{-1})$. -/
@[grind =]
theorem sqMap_eq_neg_inv (a : A) : YangBaxter.CycleSet.sqMap A a = -a⁻¹ := by
  rw [YangBaxter.CycleSet.sqMap_apply, sigma_apply, ← neg_inj, neg_neg, ← inv_eq_neg_lambda_inv]

variable (A) in
/-- The squaring map $T(a) = \sigma_a(a) = -(a^{-1})$ of a left brace $A$ packaged as an explicit
permutation of $A$ with inverse $b \mapsto (-b)^{-1}$. -/
def sqMapPerm : Equiv.Perm A where
  toFun := YangBaxter.CycleSet.sqMap A
  invFun b := (-b)⁻¹
  left_inv a := by dsimp only; rw [sqMap_eq_neg_inv, neg_neg, inv_inv]
  right_inv b := by dsimp only; rw [sqMap_eq_neg_inv, inv_inv, neg_neg]

variable (A) in
/-- Definitional equality for `LeftBrace.sqMapPerm`. -/
theorem sqMapPerm_def :
    sqMapPerm A = ⟨YangBaxter.CycleSet.sqMap A, fun b ↦ (-b)⁻¹,
      fun a ↦ by dsimp only; rw [sqMap_eq_neg_inv, neg_neg, inv_inv],
      fun b ↦ by dsimp only; rw [sqMap_eq_neg_inv, inv_inv, neg_neg]⟩ := rfl

@[simp, grind =]
theorem sqMapPerm_apply (a : A) : sqMapPerm A a = -a⁻¹ := sqMap_eq_neg_inv a

@[simp, grind =]
theorem sqMapPerm_symm_apply (b : A) : (sqMapPerm A).symm b = (-b)⁻¹ := rfl

variable (A) in
/-- The canonical cycle set of any left brace $A$ (of arbitrary cardinality) is non-degenerate. -/
instance instIsNondegenerateCycleSet : YangBaxter.CycleSet.IsNondegenerate A where
  bijective_sqMap := (sqMapPerm A).bijective

variable (A) in
/-- Non-degeneracy of the canonical cycle set of any left brace $A$. -/
theorem isNondegenerate_cycleSet : YangBaxter.CycleSet.IsNondegenerate A := inferInstance

variable (A) in
/-- Bundled canonical non-degenerate cycle set associated to a left brace $A$. -/
def toNondegenerateCycleSet : YangBaxter.NondegenerateCycleSet A where
  toCycleSet := instCycleSet
  bijective_sqMap := (sqMapPerm A).bijective

variable (A) in
/-- Definitional equality for `LeftBrace.toNondegenerateCycleSet`. -/
theorem toNondegenerateCycleSet_def :
    toNondegenerateCycleSet A =
      { toCycleSet := instCycleSet, bijective_sqMap := (sqMapPerm A).bijective } := rfl

variable (A) in
@[simp]
theorem toNondegenerateCycleSet_toCycleSet :
    (toNondegenerateCycleSet A).toCycleSet = instCycleSet := rfl

@[simp, grind =]
theorem toNondegenerateCycleSet_sigma_apply (a b : A) :
    (toNondegenerateCycleSet A).sigma a b = lambda a⁻¹ b := rfl

variable (A) in
/-- Bundled involutive non-degenerate set-theoretic Yang--Baxter solution
$r_A(a, b) = (\lambda_a(b), \lambda_{(\lambda_a(b))^{-1}}(a))$ associated to a left brace $A$. -/
def toInvolutiveNondegenerateYBESolution :
    YangBaxter.InvolutiveNondegenerateYBESolution A :=
  (toNondegenerateCycleSet A).toInvolutiveNondegenerateYBESolution

variable (A) in
/-- Definitional equality for `LeftBrace.toInvolutiveNondegenerateYBESolution`. -/
theorem toInvolutiveNondegenerateYBESolution_def :
    toInvolutiveNondegenerateYBESolution A =
      (toNondegenerateCycleSet A).toInvolutiveNondegenerateYBESolution := rfl

@[simp, grind =]
theorem toInvolutiveNondegenerateYBESolution_apply (a b : A) :
    toInvolutiveNondegenerateYBESolution A (a, b) = (lambda a b, lambda (lambda a b)⁻¹ a) := rfl

/-- Explicit formula $r_A(a, b) = (\lambda_a(b), \lambda_{(\lambda_a(b))^{-1}}(a))$ for the
canonical Yang--Baxter solution on a left brace $A$. -/
theorem toYBE_eq (a b : A) :
    YangBaxter.CycleSet.toYBE A (a, b) = (lambda a b, lambda (lambda a b)⁻¹ a) := rfl

/-- Multiplicative Yang--Baxter factorization $a \cdot b = \lambda_a(b) \cdot \rho_b(a)$ in any
left brace $A$. -/
theorem mul_eq_lambda_mul_ybeRight (a b : A) :
    a * b = lambda a b * YangBaxter.ybeRight (YangBaxter.CycleSet.toYBE A) b a := by
  calc
    a * b = a + lambda a b := mul_eq_add_lambda a b
    _ = lambda a b + a := add_comm a (lambda a b)
    _ = lambda a b * lambda (lambda a b)⁻¹ a := add_eq_mul_lambda_inv (lambda a b) a
    _ = lambda a b * YangBaxter.ybeRight (YangBaxter.CycleSet.toYBE A) b a := rfl

/-- Formula $\rho_b(a) = (\lambda_a(b))^{-1} \cdot a \cdot b$ for the right component of the
canonical Yang--Baxter solution of a left brace $A$. -/
theorem ybeRight_toYBE_eq_inv_mul (a b : A) :
    YangBaxter.ybeRight (YangBaxter.CycleSet.toYBE A) b a = (lambda a b)⁻¹ * a * b := by
  calc
    YangBaxter.ybeRight (YangBaxter.CycleSet.toYBE A) b a =
        (lambda a b)⁻¹ * (lambda a b * YangBaxter.ybeRight (YangBaxter.CycleSet.toYBE A) b a) :=
      (inv_mul_cancel_left (lambda a b) _).symm
    _ = (lambda a b)⁻¹ * (a * b) := by rw [← mul_eq_lambda_mul_ybeRight]
    _ = (lambda a b)⁻¹ * a * b := (mul_assoc _ _ _).symm

variable (A) in
/-- A left brace $A$ is trivial if and only if $\sigma_a(b) = b$ for all $a, b \in A$. -/
theorem isTrivial_iff_forall_sigma_eq :
    IsTrivial A ↔ ∀ a b : A, YangBaxter.CycleSet.sigma a b = b := by
  rw [isTrivial_iff_lambda_eq_one]
  exact ⟨fun h a b ↦ by rw [sigma_apply, h],
    fun h a b ↦ by simpa only [sigma_apply, inv_inv] using h a⁻¹ b⟩

variable (A) in
/-- A left brace $A$ is trivial if and only if its canonical Yang--Baxter solution coincides with
the coordinate twist `Prod.swap`. -/
theorem isTrivial_iff_toYBE_eq_swap :
    IsTrivial A ↔ YangBaxter.CycleSet.toYBE A = Prod.swap := by
  rw [isTrivial_iff_lambda_eq_one]
  refine ⟨fun h ↦ funext fun ⟨a, b⟩ ↦ ?_, fun h a b ↦ ?_⟩
  · simp only [toYBE_eq, h, Prod.swap_prod_mk]
  · exact congr_arg Prod.fst (congr_fun h (a, b))

variable (A) in
/-- Equivalence of triviality of a left brace $A$, triviality of its cycle set operations,
coincidence of $r_A$ with `Prod.swap`, and $\mathrm{socle}(A) = \top$. -/
theorem isTrivial_tfae :
    List.TFAE [IsTrivial A, ∀ a b : A, YangBaxter.CycleSet.sigma a b = b,
      YangBaxter.CycleSet.toYBE A = Prod.swap, socle A = ⊤] := by
  tfae_have 1 ↔ 2 := isTrivial_iff_forall_sigma_eq A
  tfae_have 1 ↔ 3 := isTrivial_iff_toYBE_eq_swap A
  tfae_have 1 ↔ 4 := isTrivial_iff_socle_eq_top
  tfae_finish

end LeftBrace

end CanonicalCycleSet

section RetractionSocle

namespace LeftBraceHom

variable {A B C : Type*} [LeftBrace A] [LeftBrace B] [LeftBrace C]

/-- Every left brace homomorphism $f : A \to B$ induces a cycle set homomorphism
$(A, \sigma) \to (B, \sigma)$ between the canonical cycle sets. -/
def toCycleSetHom (f : LeftBraceHom A B) : YangBaxter.CycleSetHom A B where
  toFun := f
  map_sigma' a b := by rw [LeftBrace.sigma_apply, LeftBrace.sigma_apply, f.map_lambda, map_inv]

/-- Definitional equality for `LeftBraceHom.toCycleSetHom`. -/
theorem toCycleSetHom_def (f : LeftBraceHom A B) :
    f.toCycleSetHom = ⟨f, fun a b ↦ by
      rw [LeftBrace.sigma_apply, LeftBrace.sigma_apply, f.map_lambda, map_inv]⟩ := rfl

@[simp, grind =]
theorem toCycleSetHom_apply (f : LeftBraceHom A B) (a : A) : f.toCycleSetHom a = f a := rfl

variable (A) in
/-- Functoriality of `LeftBraceHom.toCycleSetHom` on identity homomorphisms. -/
@[simp, grind =]
theorem toCycleSetHom_id :
    (LeftBraceHom.id A).toCycleSetHom = YangBaxter.CycleSetHom.id A := rfl

/-- Functoriality of `LeftBraceHom.toCycleSetHom` on compositions of homomorphisms. -/
@[simp, grind =]
theorem toCycleSetHom_comp (g : LeftBraceHom B C) (f : LeftBraceHom A B) :
    (g.comp f).toCycleSetHom = g.toCycleSetHom.comp f.toCycleSetHom := rfl

/-- Every left brace homomorphism $f : A \to B$ intertwines the canonical Yang--Baxter maps
`YangBaxter.CycleSet.toYBE`: $(f \times f)(r_A(a, b)) = r_B(f(a), f(b))$. -/
theorem map_toYBE (f : LeftBraceHom A B) (a b : A) :
    Prod.map f f (YangBaxter.CycleSet.toYBE A (a, b)) =
      YangBaxter.CycleSet.toYBE B (f a, f b) := by
  rw [LeftBrace.toYBE_eq, LeftBrace.toYBE_eq, Prod.map_apply, f.map_lambda, f.map_lambda, map_inv,
    f.map_lambda]

/-- Every left brace homomorphism $f : A \to B$ intertwines the bundled Yang--Baxter solutions
`LeftBrace.toInvolutiveNondegenerateYBESolution`. -/
theorem map_toInvolutiveNondegenerateYBESolution (f : LeftBraceHom A B) (a b : A) :
    Prod.map f f (LeftBrace.toInvolutiveNondegenerateYBESolution A (a, b)) =
      LeftBrace.toInvolutiveNondegenerateYBESolution B (f a, f b) :=
  f.map_toYBE a b

end LeftBraceHom

namespace LeftBraceEquiv

variable {A B C : Type*} [LeftBrace A] [LeftBrace B] [LeftBrace C]

/-- Every left brace isomorphism $e : A \simeq B$ induces a cycle set isomorphism
$(A, \sigma) \simeq (B, \sigma)$. -/
def toCycleSetEquiv (e : LeftBraceEquiv A B) : YangBaxter.CycleSetEquiv A B where
  toEquiv := e.toAddEquiv.toEquiv
  map_sigma' := e.toLeftBraceHom.toCycleSetHom.map_sigma'

/-- Definitional equality for `LeftBraceEquiv.toCycleSetEquiv`. -/
theorem toCycleSetEquiv_def (e : LeftBraceEquiv A B) :
    e.toCycleSetEquiv =
      ⟨e.toAddEquiv.toEquiv, e.toLeftBraceHom.toCycleSetHom.map_sigma'⟩ := rfl

@[simp, grind =]
theorem toCycleSetEquiv_apply (e : LeftBraceEquiv A B) (a : A) : e.toCycleSetEquiv a = e a := rfl

@[simp, grind =]
theorem toCycleSetEquiv_symm_apply (e : LeftBraceEquiv A B) (b : B) :
    e.toCycleSetEquiv.symm b = e.symm b := rfl

variable (A) in
/-- Compatibility of `LeftBraceEquiv.toCycleSetEquiv` with reflexivity. -/
@[simp, grind =]
theorem toCycleSetEquiv_refl :
    (LeftBraceEquiv.refl A).toCycleSetEquiv = YangBaxter.CycleSetEquiv.refl A := rfl

/-- Compatibility of `LeftBraceEquiv.toCycleSetEquiv` with symmetry. -/
@[simp, grind =]
theorem toCycleSetEquiv_symm (e : LeftBraceEquiv A B) :
    e.symm.toCycleSetEquiv = e.toCycleSetEquiv.symm := rfl

/-- Compatibility of `LeftBraceEquiv.toCycleSetEquiv` with transitive composition. -/
@[simp, grind =]
theorem toCycleSetEquiv_trans (e₁ : LeftBraceEquiv A B) (e₂ : LeftBraceEquiv B C) :
    (e₁.trans e₂).toCycleSetEquiv = e₁.toCycleSetEquiv.trans e₂.toCycleSetEquiv := rfl

end LeftBraceEquiv

namespace LeftBrace

variable {A : Type*} [LeftBrace A]

/-- On any left brace $A$, two elements $a, b \in A$ are equivalent under the cycle set retraction
relation $a \sim_\sigma b$ if and only if $a^{-1} \cdot b \in \mathrm{socle}(A)$. -/
theorem retractSetoid_rel_iff_inv_mul_mem_socle {a b : A} :
    YangBaxter.CycleSet.retractSetoid A a b ↔ a⁻¹ * b ∈ socle A := by
  rw [YangBaxter.CycleSet.retractSetoid_rel, mem_socle_iff_lambda_apply]
  refine ⟨fun h c ↦ ?_, fun h ↦ Equiv.ext fun c ↦ ?_⟩
  · have hc := Equiv.congr_fun h (lambda b c)
    rw [sigma_apply, sigma_apply, lambda_inv_self_apply] at hc
    rwa [lambda_mul_apply]
  · rw [sigma_apply, sigma_apply]
    calc
      lambda a⁻¹ c = lambda a⁻¹ (lambda b (lambda b⁻¹ c)) := by rw [apply_lambda_inv_self]
      _ = lambda (a⁻¹ * b) (lambda b⁻¹ c) := (lambda_mul_apply _ _ _).symm
      _ = lambda b⁻¹ c := h (lambda b⁻¹ c)

/-- On any left brace $A$, two elements $a, b \in A$ are equivalent under the cycle set retraction
relation $a \sim_\sigma b$ if and only if $-a + b \in \mathrm{socle}(A)$. -/
theorem retractSetoid_rel_iff_neg_add_mem_socle {a b : A} :
    YangBaxter.CycleSet.retractSetoid A a b ↔ -a + b ∈ socle A := by
  rw [retractSetoid_rel_iff_inv_mul_mem_socle, inv_mul_mem_iff_neg_add_mem (socle A)]

variable (A) in
/-- On any left brace $A$, the Etingof--Schedler--Soloviev retraction congruence coincides with
the multiplicative left coset relation modulo `LeftBrace.socle` $A$. -/
theorem retractSetoid_eq_leftRel_socle :
    YangBaxter.CycleSet.retractSetoid A = QuotientGroup.leftRel (socle A) :=
  Setoid.ext fun _ _ ↦
    retractSetoid_rel_iff_inv_mul_mem_socle.trans QuotientGroup.leftRel_apply.symm

variable (A) in
/-- On any left brace $A$, the Etingof--Schedler--Soloviev retraction congruence coincides with
the additive left coset relation modulo `LeftBrace.socle` $A$. -/
theorem retractSetoid_eq_addLeftRel_socle :
    YangBaxter.CycleSet.retractSetoid A =
      QuotientAddGroup.leftRel (IsLeftIdeal.toAddSubgroup (socle A)) := by
  rw [retractSetoid_eq_leftRel_socle, leftRel_eq_addLeftRel (socle A)]

variable (A) in
/-- Canonical underlying bijection $\mathrm{Ret}(A) \simeq A / \mathrm{socle}(A)_{\mathrm{add}}$
for a left brace $A$. -/
def retEquivQuotientSocle :
    YangBaxter.CycleSet.Ret A ≃ A ⧸ IsLeftIdeal.toAddSubgroup (socle A) where
  toFun := Quotient.lift (Quotient.mk (socle A)) fun a b hab ↦
    (Quotient.mk_apply (socle A) a).trans
      ((Quotient.sound (retractSetoid_eq_addLeftRel_socle A ▸ hab)).trans
        (Quotient.mk_apply (socle A) b).symm)
  invFun := Quotient.lift YangBaxter.CycleSet.retMk fun _ _ hab ↦
    Quotient.sound (retractSetoid_eq_addLeftRel_socle A ▸ hab)
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn q fun _ ↦ rfl

variable (A) in
/-- Definitional equality for `LeftBrace.retEquivQuotientSocle`. -/
theorem retEquivQuotientSocle_def :
    retEquivQuotientSocle A = ⟨Quotient.lift (Quotient.mk (socle A)) fun a b hab ↦
        (Quotient.mk_apply (socle A) a).trans
          ((Quotient.sound (retractSetoid_eq_addLeftRel_socle A ▸ hab)).trans
            (Quotient.mk_apply (socle A) b).symm),
      Quotient.lift YangBaxter.CycleSet.retMk fun _ _ hab ↦
        Quotient.sound (retractSetoid_eq_addLeftRel_socle A ▸ hab),
      fun q ↦ Quotient.inductionOn q fun _ ↦ rfl,
      fun q ↦ Quotient.inductionOn q fun _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem retEquivQuotientSocle_apply (a : A) :
    retEquivQuotientSocle A (YangBaxter.CycleSet.retMk a) = Quotient.mk (socle A) a := rfl

@[simp, grind =]
theorem retEquivQuotientSocle_symm_apply (a : A) :
    (retEquivQuotientSocle A).symm (Quotient.mk (socle A) a) = YangBaxter.CycleSet.retMk a := rfl

variable (A) in
/-- Canonical cycle set isomorphism $\mathrm{Ret}(A) \simeq A / \mathrm{socle}(A)_{\mathrm{add}}$
for a left brace $A$ of arbitrary cardinality. -/
def retCycleSetEquivQuotientSocle :
    YangBaxter.CycleSetEquiv (YangBaxter.CycleSet.Ret A)
      (A ⧸ IsLeftIdeal.toAddSubgroup (socle A)) where
  toEquiv := retEquivQuotientSocle A
  map_sigma' q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun a b ↦
    (Quotient.mk (socle A)).toCycleSetHom.map_sigma a b

variable (A) in
/-- Definitional equality for `LeftBrace.retCycleSetEquivQuotientSocle`. -/
theorem retCycleSetEquivQuotientSocle_def :
    retCycleSetEquivQuotientSocle A = ⟨retEquivQuotientSocle A,
      fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun a b ↦
        (Quotient.mk (socle A)).toCycleSetHom.map_sigma a b⟩ := rfl

@[simp, grind =]
theorem retCycleSetEquivQuotientSocle_apply (a : A) :
    retCycleSetEquivQuotientSocle A (YangBaxter.CycleSet.retMk a) = Quotient.mk (socle A) a := rfl

variable (A) in
@[simp, grind =]
theorem retCycleSetEquivQuotientSocle_toEquiv :
    (retCycleSetEquivQuotientSocle A).toEquiv = retEquivQuotientSocle A := rfl

@[simp, grind =]
theorem retCycleSetEquivQuotientSocle_symm_apply (a : A) :
    (retCycleSetEquivQuotientSocle A).symm (Quotient.mk (socle A) a) =
      YangBaxter.CycleSet.retMk a := rfl

end LeftBrace

end RetractionSocle

section ZMod4Witness

namespace ZMod4LeftBrace

/-- Explicit residue formula $\sigma_a(b) = (1 + 2a)b \pmod{4}$ for the canonical cycle set
operation on `ZMod4LeftBrace`. -/
@[grind =]
theorem sigma_apply_val (a b : ZMod4LeftBrace) :
    (YangBaxter.CycleSet.sigma a b).val = (1 + 2 * a.val) * b.val := by
  rw [LeftBrace.sigma_apply, lambda_apply_val, val_inv]
  revert a b
  decide

/-- On `ZMod4LeftBrace`, $\sigma_1(1) = 3$. -/
theorem sigma_mk1_mk1 : YangBaxter.CycleSet.sigma (mk 1) (mk 1) = mk 3 :=
  ext (by rw [sigma_apply_val]; rfl)

/-- On `ZMod4LeftBrace`, the cycle set permutation $\sigma_1$ is distinct from the identity
permutation. -/
theorem sigma_mk1_ne_one : YangBaxter.CycleSet.sigma (mk 1) ≠ 1 := by
  intro h
  have h1 : YangBaxter.CycleSet.sigma (mk 1) (mk 1) = mk 1 := Equiv.congr_fun h (mk 1)
  rw [sigma_mk1_mk1] at h1
  have hv : (3 : ZMod 4) = 1 := congr_arg val h1
  revert hv
  decide

/-- On `ZMod4LeftBrace`, $r(1, 1) = (3, 3)$. -/
theorem toYBE_mk1_mk1 :
    YangBaxter.CycleSet.toYBE ZMod4LeftBrace (mk 1, mk 1) = (mk 3, mk 3) := by
  rw [LeftBrace.toYBE_eq, lambda_mk1_mk1]
  refine Prod.ext rfl (ext ?_)
  rw [lambda_apply_val, val_inv]
  rfl

/-- The canonical Yang--Baxter solution on `ZMod4LeftBrace` is distinct from `Prod.swap`. -/
theorem toYBE_ne_swap : YangBaxter.CycleSet.toYBE ZMod4LeftBrace ≠ Prod.swap := by
  intro h
  have h1 : (YangBaxter.CycleSet.toYBE ZMod4LeftBrace (mk 1, mk 1)).1.val = (1 : ZMod 4) :=
    congr_arg (fun p ↦ p.1.val) (congr_fun h (mk 1, mk 1))
  rw [toYBE_mk1_mk1] at h1
  revert h1
  decide

/-- The retraction congruence on `ZMod4LeftBrace` is distinct from $\bot$. -/
theorem retractSetoid_ne_bot : YangBaxter.CycleSet.retractSetoid ZMod4LeftBrace ≠ ⊥ := by
  intro hbot
  have hrel : YangBaxter.CycleSet.retractSetoid ZMod4LeftBrace (mk 0) (mk 2) := by
    rw [LeftBrace.retractSetoid_rel_iff_neg_add_mem_socle, socle_eq_torsionLeftIdeal_two,
      LeftBrace.mem_torsionLeftIdeal_iff]
    decide
  rw [hbot, Setoid.bot_def] at hrel
  revert hrel
  decide

/-- The retraction congruence on `ZMod4LeftBrace` is distinct from $\top$. -/
theorem retractSetoid_ne_top : YangBaxter.CycleSet.retractSetoid ZMod4LeftBrace ≠ ⊤ := by
  intro htop
  have hrel : YangBaxter.CycleSet.retractSetoid ZMod4LeftBrace (mk 0) (mk 1) :=
    htop ▸ (_root_.trivial : (⊤ : Setoid ZMod4LeftBrace) (mk 0) (mk 1))
  rw [LeftBrace.retractSetoid_rel_iff_neg_add_mem_socle, socle_eq_torsionLeftIdeal_two,
    LeftBrace.mem_torsionLeftIdeal_iff] at hrel
  revert hrel
  decide

/-- The canonical cycle set of `ZMod4LeftBrace` is not simple. -/
theorem not_isSimple_cycleSet : ¬ YangBaxter.CycleSet.IsSimple ZMod4LeftBrace := fun hS ↦
  (hS.eq_bot_or_eq_top_of_isCongruence (YangBaxter.CycleSet.retractSetoid ZMod4LeftBrace)).elim
    retractSetoid_ne_bot retractSetoid_ne_top

end ZMod4LeftBrace

namespace LeftBrace

/-- Concrete witness of a nontrivial left brace whose canonical Yang--Baxter solution is distinct
from `Prod.swap`. -/
theorem exists_nontrivial_leftBrace_nonSwap_ybe :
    ∃ (A : Type) (inst : LeftBrace A),
      Nontrivial A ∧ @YangBaxter.CycleSet.toYBE A (@instCycleSet A inst) ≠ Prod.swap :=
  ⟨ZMod4LeftBrace, inferInstance, inferInstance, ZMod4LeftBrace.toYBE_ne_swap⟩

end LeftBrace

end ZMod4Witness
