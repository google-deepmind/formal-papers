module

public import PaperLib.Analysis.OperatorAlgebraClassification.ToeplitzOp
public import PaperLib.Analysis.CStarAlgebra.PureState

/-!
# Trivial Toeplitz Extensions, Halmos Lift Formula, and Unital Bott Periodicity

Constructs the closed-graph unital and nonunital Toeplitz extensions
- $0 \to \mathcal{K}_\pi(R) \to \mathcal{T}(\pi) \to \mathrm{UnitalLoop}\, R \to 0$
  (`TrivialToeplitz π`), and
- $0 \to \mathcal{K}_\pi(A) \to \mathcal{T}_0(\pi) \to SA \to 0$
  (`TrivialToeplitzZero π`),

computes the index of `unitalBottLoop R` along the unital Toeplitz extension via an explicit
Halmos unitary lift of the Bott isometry $V = T_u$:
$$\delta_{\mathcal{T}(\pi)}\bigl((NK_1.\mathrm{unitalEquiv})^{-1}
    (\mathrm{unitalBottLoop}\, R\, x)\bigr)
  = -NK_0(\mathrm{compactTopLeft}\, \pi)\bigl((NK_0.\mathrm{unitalEquiv}\, R)^{-1}(x)\bigr),$$
and deduces injectivity of `unitalBottLoop R` and the natural unital Bott periodicity isomorphism
`unitalBottEquiv : StarProjection.OrderedK0 R ≃+ NK1 (Suspension R)`.

## Main declarations

* `CStarAlgebra.trivialToeplitzSubalgebra`, `CStarAlgebra.TrivialToeplitz`,
  `CStarAlgebra.TrivialToeplitz.incl`, `CStarAlgebra.TrivialToeplitz.symHom`,
  `CStarAlgebra.TrivialToeplitz.exact`, `CStarAlgebra.TrivialToeplitz.nontrivial`:
  closed-graph unital Toeplitz extension and its exactness and non-vacuity witness.
* `CStarAlgebra.trivialToeplitzZeroSubalgebra`, `CStarAlgebra.TrivialToeplitzZero`,
  `CStarAlgebra.TrivialToeplitzZero.incl`, `CStarAlgebra.TrivialToeplitzZero.symHom`,
  `CStarAlgebra.TrivialToeplitzZero.exact`, `CStarAlgebra.TrivialToeplitzZero.nontrivial`:
  closed-graph nonunital Toeplitz extension and its exactness and non-vacuity witness.
* `CStarAlgebra.unitalUnitizationLiftUnitary`,
  `CStarAlgebra.indexHom_trivialToeplitz_unitalBottLoop`:
  unitization lift of a matrix unitary and the Halmos lift index formula for `unitalBottLoop`.
* `CStarAlgebra.unitalBottLoop_injective`, `CStarAlgebra.unitalBottEquiv`,
  `CStarAlgebra.map_ofSuspension_unitalBottEquiv`, `CStarAlgebra.unitalBottEquiv_natural`:
  injectivity of the Bott loop map and the natural unital Bott periodicity isomorphism.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Topology Matrix

namespace CStarAlgebra

/-! ### Section 1: Closed-Graph Unital and Nonunital Toeplitz Algebras -/

section TrivialToeplitzDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Canonical non-unital $*$-representation underlying a unital $*$-representation, fixing
the `NonUnitalCStarAlgebra` instance path to avoid instance-diamond unfolding. -/
noncomputable def toNonUnitalRep {R : Type*} [CStarAlgebra R]
    (π : R →⋆ₐ[ℂ] (H →L[ℂ] H)) : R →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
  π.toNonUnitalStarAlgHom

/-- The diagonal representation associated to `toNonUnitalRep π` maps `1` to the identity
operator on `HilbertSeq H`. -/
lemma diagRep_toNonUnitalRep_one {R : Type*} [CStarAlgebra R]
    (π : R →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    diagRp (toNonUnitalRep π) 1 = 1 :=
  diagRep_one π


/-- Closed-graph unital Toeplitz subalgebra
$\mathcal{T}(\pi) = \{(A, f) \in \mathcal{B}(\ell^2(\mathbb{N}, H)) \times \mathrm{UnitalLoop}\, R
\mid A - T_f \in \mathcal{K}_\pi(R)\}$. -/
noncomputable def trivialToeplitzSubalgebra {R : Type*} [CStarAlgebra R]
    (π : R →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    StarSubalgebra ℂ ((HilbertSeq H →L[ℂ] HilbertSeq H) × UnitalLoop R) where
  carrier := { x | x.1 - toeplitzOp (toNonUnitalRep π) (UnitalLoop.toLoopCStar R x.2) ∈
    compactSubalgebra (toNonUnitalRep π) }
  one_mem' := by
    change (1 : HilbertSeq H →L[ℂ] HilbertSeq H) -
        toeplitzOp (toNonUnitalRep π) (UnitalLoop.toLoopCStar R 1) ∈
      compactSubalgebra (toNonUnitalRep π)
    have h1 : UnitalLoop.toLoopCStar R 1 = LoopCStar.const R 1 := LoopCStar.ext fun _ ↦ rfl
    rw [h1, toeplitzOp_const, diagRep_toNonUnitalRep_one, sub_self]
    exact zero_mem _
  mul_mem' {x y} hx hy := by
    change x.1 * y.1 -
        toeplitzOp (toNonUnitalRep π) (UnitalLoop.toLoopCStar R (x.2 * y.2)) ∈
      compactSubalgebra (toNonUnitalRep π)
    let π' := toNonUnitalRep π
    set fx := UnitalLoop.toLoopCStar R x.2
    set fy := UnitalLoop.toLoopCStar R y.2
    set k₁ := x.1 - toeplitzOp π' fx
    set k₂ := y.1 - toeplitzOp π' fy
    have hx' : x.1 = k₁ + toeplitzOp π' fx := (sub_add_cancel x.1 _).symm
    have hy' : y.1 = k₂ + toeplitzOp π' fy := (sub_add_cancel y.1 _).symm
    have hdecomp : x.1 * y.1 - toeplitzOp π' (UnitalLoop.toLoopCStar R (x.2 * y.2)) =
        k₁ * k₂ + k₁ * toeplitzOp π' fy + toeplitzOp π' fx * k₂ +
          (toeplitzOp π' fx * toeplitzOp π' fy - toeplitzOp π' (fx * fy)) := by
      have hmul_loop : UnitalLoop.toLoopCStar R (x.2 * y.2) = fx * fy :=
        map_mul (UnitalLoop.toLoopCStar R) x.2 y.2
      rw [hmul_loop, hx', hy']
      noncomm_ring
    rw [hdecomp]
    exact add_mem
      (add_mem (add_mem (mul_mem hx hy) (mul_toeplitzOp_mem_compactSubalgebra π' fy hx))
        (toeplitzOp_mul_mem_compactSubalgebra π' fx hy))
      (toeplitzOp_mul_sub_mem_compactSubalgebra π' fx fy)
  add_mem' {x y} hx hy := by
    change (x.1 + y.1) - toeplitzOp (toNonUnitalRep π)
        (UnitalLoop.toLoopCStar R (x.2 + y.2)) ∈ compactSubalgebra (toNonUnitalRep π)
    rw [map_add, toeplitzOp_add, add_sub_add_comm]
    exact add_mem hx hy
  zero_mem' := by
    change (0 : HilbertSeq H →L[ℂ] HilbertSeq H) -
        toeplitzOp (toNonUnitalRep π) (UnitalLoop.toLoopCStar R 0) ∈
      compactSubalgebra (toNonUnitalRep π)
    rw [map_zero, toeplitzOp_zero, sub_self]
    exact zero_mem _
  algebraMap_mem' c := by
    change algebraMap ℂ (HilbertSeq H →L[ℂ] HilbertSeq H) c -
        toeplitzOp (toNonUnitalRep π)
          (UnitalLoop.toLoopCStar R (algebraMap ℂ (UnitalLoop R) c)) ∈
      compactSubalgebra (toNonUnitalRep π)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
      toeplitzOp_smul]
    have h1 : UnitalLoop.toLoopCStar R 1 = LoopCStar.const R 1 := LoopCStar.ext fun _ ↦ rfl
    rw [h1, toeplitzOp_const, diagRep_toNonUnitalRep_one, sub_self]
    exact zero_mem _
  star_mem' {x} hx := by
    change star x.1 - toeplitzOp (toNonUnitalRep π)
        (UnitalLoop.toLoopCStar R (star x.2)) ∈ compactSubalgebra (toNonUnitalRep π)
    rw [map_star, toeplitzOp_star, ← star_sub]
    exact star_mem hx

/-- The closed-graph unital Toeplitz subalgebra `trivialToeplitzSubalgebra π` is norm-closed. -/
instance isClosed_trivialToeplitzSubalgebra {R : Type*} [CStarAlgebra R]
    (π : R →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    IsClosed (trivialToeplitzSubalgebra π :
      Set ((HilbertSeq H →L[ℂ] HilbertSeq H) × UnitalLoop R)) := by
  have hcont : Continuous (fun x : (HilbertSeq H →L[ℂ] HilbertSeq H) × UnitalLoop R ↦
      x.1 - toeplitzOp (toNonUnitalRep π) (UnitalLoop.toLoopCStar R x.2)) :=
    continuous_fst.sub
      ((continuous_toeplitzOp (toNonUnitalRep π)).comp
        ((map_continuous (UnitalLoop.toLoopCStar R)).comp continuous_snd))
  exact (isClosed_compactSubalgebra (toNonUnitalRep π)).preimage hcont

/-- The unital trivial Toeplitz $C^*$-algebra $\mathcal{T}(\pi)$ associated to a unital
$*$-representation $\pi : R \to_{\star a} \mathcal{B}(H)$. -/
def TrivialToeplitz {R : Type*} [CStarAlgebra R] (π : R →⋆ₐ[ℂ] (H →L[ℂ] H)) : Type _ :=
  trivialToeplitzSubalgebra π

/-- Canonical unital $C^*$-algebra structure on `TrivialToeplitz π` inherited from
`trivialToeplitzSubalgebra π`. -/
noncomputable instance TrivialToeplitz.instCStarAlgebra {R : Type*} [CStarAlgebra R]
    (π : R →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    CStarAlgebra (TrivialToeplitz π) :=
  inferInstanceAs (CStarAlgebra (trivialToeplitzSubalgebra π))

/-- Spectral partial order on `TrivialToeplitz π`. -/
noncomputable instance TrivialToeplitz.instPartialOrder {R : Type*} [CStarAlgebra R]
    (π : R →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    PartialOrder (TrivialToeplitz π) :=
  CStarAlgebra.spectralOrder (TrivialToeplitz π)

/-- Spectral $*$-ordered ring structure on `TrivialToeplitz π`. -/
noncomputable instance TrivialToeplitz.instStarOrderedRing {R : Type*} [CStarAlgebra R]
    (π : R →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    StarOrderedRing (TrivialToeplitz π) :=
  CStarAlgebra.spectralOrderedRing (TrivialToeplitz π)

namespace TrivialToeplitz

variable {R : Type*} [CStarAlgebra R] (π : R →⋆ₐ[ℂ] (H →L[ℂ] H))

/-- Constructor for `TrivialToeplitz π`. -/
def mk (op : HilbertSeq H →L[ℂ] HilbertSeq H) (sym : UnitalLoop R)
    (h : op - toeplitzOp (toNonUnitalRep π) (UnitalLoop.toLoopCStar R sym) ∈
      compactSubalgebra (toNonUnitalRep π)) : TrivialToeplitz π :=
  ⟨(op, sym), h⟩

/-- Operator component of an element of `TrivialToeplitz π`. -/
def op (x : TrivialToeplitz π) : HilbertSeq H →L[ℂ] HilbertSeq H := x.val.1

/-- Symbol component of an element of `TrivialToeplitz π`. -/
def sym (x : TrivialToeplitz π) : UnitalLoop R := x.val.2

/-- Operator component of `TrivialToeplitz.mk`. -/
@[simp] lemma op_mk (A : HilbertSeq H →L[ℂ] HilbertSeq H) (f : UnitalLoop R)
    (h : A - toeplitzOp (toNonUnitalRep π) (UnitalLoop.toLoopCStar R f) ∈
      compactSubalgebra (toNonUnitalRep π)) :
    op π (mk π A f h) = A := rfl

/-- Symbol component of `TrivialToeplitz.mk`. -/
@[simp] lemma sym_mk (A : HilbertSeq H →L[ℂ] HilbertSeq H) (f : UnitalLoop R)
    (h : A - toeplitzOp (toNonUnitalRep π) (UnitalLoop.toLoopCStar R f) ∈
      compactSubalgebra (toNonUnitalRep π)) :
    sym π (mk π A f h) = f := rfl

/-- Extensionality for `TrivialToeplitz π` in terms of operator and symbol components. -/
@[ext] theorem ext {x y : TrivialToeplitz π}
    (hop : op π x = op π y) (hsym : sym π x = sym π y) : x = y :=
  Subtype.ext (Prod.ext hop hsym)

/-- `op π` maps `0` to `0`. -/
@[simp] lemma op_zero : op π 0 = 0 := rfl

/-- `sym π` maps `0` to `0`. -/
@[simp] lemma sym_zero : sym π 0 = 0 := rfl

/-- `op π` maps `1` to `1`. -/
@[simp] lemma op_one : op π 1 = 1 := rfl

/-- `sym π` maps `1` to `1`. -/
@[simp] lemma sym_one : sym π 1 = 1 := rfl

/-- `op π` preserves addition. -/
@[simp] lemma op_add (x y : TrivialToeplitz π) : op π (x + y) = op π x + op π y := rfl

/-- `sym π` preserves addition. -/
@[simp] lemma sym_add (x y : TrivialToeplitz π) : sym π (x + y) = sym π x + sym π y := rfl

/-- `op π` preserves subtraction. -/
@[simp] lemma op_sub (x y : TrivialToeplitz π) : op π (x - y) = op π x - op π y := rfl

/-- `sym π` preserves subtraction. -/
@[simp] lemma sym_sub (x y : TrivialToeplitz π) : sym π (x - y) = sym π x - sym π y := rfl

/-- `op π` preserves multiplication. -/
@[simp] lemma op_mul (x y : TrivialToeplitz π) : op π (x * y) = op π x * op π y := rfl

/-- `sym π` preserves multiplication. -/
@[simp] lemma sym_mul (x y : TrivialToeplitz π) : sym π (x * y) = sym π x * sym π y := rfl

/-- `op π` preserves complex scalar multiplication. -/
@[simp] lemma op_smul (c : ℂ) (x : TrivialToeplitz π) : op π (c • x) = c • op π x := rfl

/-- `sym π` preserves complex scalar multiplication. -/
@[simp] lemma sym_smul (c : ℂ) (x : TrivialToeplitz π) : sym π (c • x) = c • sym π x := rfl

/-- `op π` preserves the $*$-involution. -/
@[simp] lemma op_star (x : TrivialToeplitz π) : op π (star x) = star (op π x) := rfl

/-- `sym π` preserves the $*$-involution. -/
@[simp] lemma sym_star (x : TrivialToeplitz π) : sym π (star x) = star (sym π x) := rfl

/-- Operator projection $\mathcal{T}(\pi) \to_{\star a} \mathcal{B}(\ell^2(\mathbb{N}, H))$. -/
def opHom : TrivialToeplitz π →⋆ₐ[ℂ] (HilbertSeq H →L[ℂ] HilbertSeq H) where
  toFun := op π
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- Application formula for `TrivialToeplitz.opHom π`. -/
@[simp] lemma opHom_apply (x : TrivialToeplitz π) : opHom π x = op π x := rfl

/-- Canonical Toeplitz lift $f \mapsto (T_f, f) \in \mathcal{T}(\pi)$. -/
noncomputable def lift (f : UnitalLoop R) : TrivialToeplitz π :=
  mk π (toeplitzOp (toNonUnitalRep π) (UnitalLoop.toLoopCStar R f)) f (by
    rw [sub_self]; exact zero_mem _)

/-- Ideal inclusion $\mathcal{K}_\pi(R) \hookrightarrow \mathcal{T}(\pi)$. -/
noncomputable def incl :
    CompactStabAlg (toNonUnitalRep π) →⋆ₙₐ[ℂ] TrivialToeplitz π where
  toFun k := mk π (compactVal (toNonUnitalRep π) k) 0 (by
    rw [map_zero, toeplitzOp_zero, sub_zero]; exact k.property)
  map_zero' := ext π rfl rfl
  map_add' _ _ := ext π rfl (zero_add _).symm
  map_smul' _ _ := ext π rfl (smul_zero _).symm
  map_mul' _ _ := ext π rfl (zero_mul _).symm
  map_star' _ := ext π rfl (star_zero _).symm

/-- Operator component of `TrivialToeplitz.incl π k`. -/
@[simp] lemma op_incl (k : CompactStabAlg (toNonUnitalRep π)) :
    op π (incl π k) = compactVal (toNonUnitalRep π) k := rfl

/-- Symbol component of `TrivialToeplitz.incl π k` vanishes. -/
@[simp] lemma sym_incl (k : CompactStabAlg (toNonUnitalRep π)) :
    sym π (incl π k) = 0 := rfl

/-- Injectivity of the ideal inclusion $\mathcal{K}_\pi(R) \hookrightarrow \mathcal{T}(\pi)$. -/
theorem incl_injective : Function.Injective (incl π) := fun _ _ h ↦
  compactVal_injective (toNonUnitalRep π) (congrArg (op π) h)

/-- Symbol quotient homomorphism $\mathcal{T}(\pi) \to_{\star a} \mathrm{UnitalLoop}\, R$. -/
def symHom : TrivialToeplitz π →⋆ₐ[ℂ] UnitalLoop R where
  toFun := sym π
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- Application formula for `TrivialToeplitz.symHom π`. -/
@[simp] lemma symHom_apply (x : TrivialToeplitz π) : symHom π x = sym π x := rfl

/-- Surjectivity of the symbol quotient homomorphism
$\mathcal{T}(\pi) \to \mathrm{UnitalLoop}\, R$. -/
theorem symHom_surjective : Function.Surjective (symHom π).toNonUnitalStarAlgHom :=
  fun f ↦ ⟨lift π f, rfl⟩

/-- Exactness of the unital Toeplitz extension
$0 \to \mathcal{K}_\pi(R) \to \mathcal{T}(\pi) \to \mathrm{UnitalLoop}\, R \to 0$ at
$\mathcal{T}(\pi)$. -/
theorem exact (x : TrivialToeplitz π) :
    (symHom π).toNonUnitalStarAlgHom x = 0 ↔
      ∃ k : CompactStabAlg (toNonUnitalRep π), incl π k = x := by
  constructor
  · intro hx
    have hmem : op π x ∈ compactSubalgebra (toNonUnitalRep π) := by
      have hx' := x.property
      change op π x - toeplitzOp (toNonUnitalRep π) (UnitalLoop.toLoopCStar R (sym π x)) ∈
        compactSubalgebra (toNonUnitalRep π) at hx'
      have hsym0 : sym π x = 0 := hx
      rw [hsym0, map_zero, toeplitzOp_zero, sub_zero] at hx'
      exact hx'
    exact ⟨compactMk (toNonUnitalRep π) (op π x) hmem, ext π rfl hx.symm⟩
  · rintro ⟨k, rfl⟩
    rfl

/-- Non-vacuity: `TrivialToeplitz π` is nontrivial whenever `R` is nontrivial. -/
theorem nontrivial [Nontrivial R] : Nontrivial (TrivialToeplitz π) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (α := R)
    (congrArg (fun x ↦ UnitalLoop.evalZero R (sym π x)) h)⟩⟩

end TrivialToeplitz

/-- Closed-graph nonunital Toeplitz subalgebra
$\mathcal{T}_0(\pi) = \{(A, f) \in \mathcal{B}(\ell^2(\mathbb{N}, H)) \times SA
\mid A - T_f \in \mathcal{K}_\pi(A)\}$. -/
noncomputable def trivialToeplitzZeroSubalgebra {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    NonUnitalStarSubalgebra ℂ ((HilbertSeq H →L[ℂ] HilbertSeq H) × Suspension A) where
  carrier := { x | x.1 - toeplitzOp π (LoopCStar.ofSuspension A x.2) ∈ compactSubalgebra π }
  mul_mem' {x y} hx hy := by
    change x.1 * y.1 - toeplitzOp π (LoopCStar.ofSuspension A (x.2 * y.2)) ∈ compactSubalgebra π
    set fx := LoopCStar.ofSuspension A x.2
    set fy := LoopCStar.ofSuspension A y.2
    set k₁ := x.1 - toeplitzOp π fx
    set k₂ := y.1 - toeplitzOp π fy
    have hx' : x.1 = k₁ + toeplitzOp π fx := (sub_add_cancel x.1 _).symm
    have hy' : y.1 = k₂ + toeplitzOp π fy := (sub_add_cancel y.1 _).symm
    have hdecomp : x.1 * y.1 - toeplitzOp π (LoopCStar.ofSuspension A (x.2 * y.2)) =
        k₁ * k₂ + k₁ * toeplitzOp π fy + toeplitzOp π fx * k₂ +
          (toeplitzOp π fx * toeplitzOp π fy - toeplitzOp π (fx * fy)) := by
      have hmul_loop : LoopCStar.ofSuspension A (x.2 * y.2) = fx * fy :=
        map_mul (LoopCStar.ofSuspension A) x.2 y.2
      rw [hmul_loop, hx', hy']
      noncomm_ring
    rw [hdecomp]
    exact add_mem
      (add_mem (add_mem (mul_mem hx hy) (mul_toeplitzOp_mem_compactSubalgebra π fy hx))
        (toeplitzOp_mul_mem_compactSubalgebra π fx hy))
      (toeplitzOp_mul_sub_mem_compactSubalgebra π fx fy)
  add_mem' {x y} hx hy := by
    change (x.1 + y.1) - toeplitzOp π (LoopCStar.ofSuspension A (x.2 + y.2)) ∈
      compactSubalgebra π
    rw [map_add, toeplitzOp_add, add_sub_add_comm]
    exact add_mem hx hy
  zero_mem' := by
    change (0 : HilbertSeq H →L[ℂ] HilbertSeq H) -
        toeplitzOp π (LoopCStar.ofSuspension A 0) ∈ compactSubalgebra π
    rw [map_zero, toeplitzOp_zero, sub_self]
    exact zero_mem _
  smul_mem' c {x} hx := by
    change c • x.1 - toeplitzOp π (LoopCStar.ofSuspension A (c • x.2)) ∈ compactSubalgebra π
    rw [map_smul, toeplitzOp_smul, ← smul_sub]
    exact SMulMemClass.smul_mem c hx
  star_mem' {x} hx := by
    change star x.1 - toeplitzOp π (LoopCStar.ofSuspension A (star x.2)) ∈ compactSubalgebra π
    rw [map_star, toeplitzOp_star, ← star_sub]
    exact star_mem hx

/-- The closed-graph nonunital Toeplitz subalgebra `trivialToeplitzZeroSubalgebra π` is
norm-closed. -/
instance isClosed_trivialToeplitzZeroSubalgebra {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    IsClosed (trivialToeplitzZeroSubalgebra π :
      Set ((HilbertSeq H →L[ℂ] HilbertSeq H) × Suspension A)) := by
  have hcont : Continuous (fun x : (HilbertSeq H →L[ℂ] HilbertSeq H) × Suspension A ↦
      x.1 - toeplitzOp π (LoopCStar.ofSuspension A x.2)) :=
    continuous_fst.sub
      ((continuous_toeplitzOp π).comp
        ((map_continuous (LoopCStar.ofSuspension A)).comp continuous_snd))
  exact (isClosed_compactSubalgebra π).preimage hcont

/-- The nonunital trivial Toeplitz $C^*$-algebra $\mathcal{T}_0(\pi)$ associated to a
$*$-representation $\pi : A \to^{\star} \mathcal{B}(H)$. -/
def TrivialToeplitzZero {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : Type _ :=
  trivialToeplitzZeroSubalgebra π

/-- Canonical nonunital $C^*$-algebra structure on `TrivialToeplitzZero π` inherited from
`trivialToeplitzZeroSubalgebra π`. -/
noncomputable instance TrivialToeplitzZero.instNonUnitalCStarAlgebra {A : Type*}
    [NonUnitalCStarAlgebra A] (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    NonUnitalCStarAlgebra (TrivialToeplitzZero π) :=
  inferInstanceAs (NonUnitalCStarAlgebra (trivialToeplitzZeroSubalgebra π))

/-- Spectral partial order on `TrivialToeplitzZero π`. -/
noncomputable instance TrivialToeplitzZero.instPartialOrder {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    PartialOrder (TrivialToeplitzZero π) :=
  CStarAlgebra.spectralOrder (TrivialToeplitzZero π)

/-- Spectral $*$-ordered ring structure on `TrivialToeplitzZero π`. -/
noncomputable instance TrivialToeplitzZero.instStarOrderedRing {A : Type*}
    [NonUnitalCStarAlgebra A] (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    StarOrderedRing (TrivialToeplitzZero π) :=
  CStarAlgebra.spectralOrderedRing (TrivialToeplitzZero π)

namespace TrivialToeplitzZero

variable {A : Type*} [NonUnitalCStarAlgebra A] (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))

/-- Constructor for `TrivialToeplitzZero π`. -/
def mk (op : HilbertSeq H →L[ℂ] HilbertSeq H) (sym : Suspension A)
    (h : op - toeplitzOp π (LoopCStar.ofSuspension A sym) ∈ compactSubalgebra π) :
    TrivialToeplitzZero π :=
  ⟨(op, sym), h⟩

/-- Operator component of an element of `TrivialToeplitzZero π`. -/
def op (x : TrivialToeplitzZero π) : HilbertSeq H →L[ℂ] HilbertSeq H := x.val.1

/-- Symbol component of an element of `TrivialToeplitzZero π`. -/
def sym (x : TrivialToeplitzZero π) : Suspension A := x.val.2

/-- Operator component of `TrivialToeplitzZero.mk`. -/
@[simp] lemma op_mk (T : HilbertSeq H →L[ℂ] HilbertSeq H) (f : Suspension A)
    (h : T - toeplitzOp π (LoopCStar.ofSuspension A f) ∈ compactSubalgebra π) :
    op π (mk π T f h) = T := rfl

/-- Symbol component of `TrivialToeplitzZero.mk`. -/
@[simp] lemma sym_mk (T : HilbertSeq H →L[ℂ] HilbertSeq H) (f : Suspension A)
    (h : T - toeplitzOp π (LoopCStar.ofSuspension A f) ∈ compactSubalgebra π) :
    sym π (mk π T f h) = f := rfl

/-- Extensionality for `TrivialToeplitzZero π` in terms of operator and symbol components. -/
@[ext] theorem ext {x y : TrivialToeplitzZero π}
    (hop : op π x = op π y) (hsym : sym π x = sym π y) : x = y :=
  Subtype.ext (Prod.ext hop hsym)

/-- `op π` maps `0` to `0`. -/
@[simp] lemma op_zero : op π 0 = 0 := rfl

/-- `sym π` maps `0` to `0`. -/
@[simp] lemma sym_zero : sym π 0 = 0 := rfl

/-- `op π` preserves addition. -/
@[simp] lemma op_add (x y : TrivialToeplitzZero π) : op π (x + y) = op π x + op π y := rfl

/-- `sym π` preserves addition. -/
@[simp] lemma sym_add (x y : TrivialToeplitzZero π) : sym π (x + y) = sym π x + sym π y := rfl

/-- `op π` preserves subtraction. -/
@[simp] lemma op_sub (x y : TrivialToeplitzZero π) : op π (x - y) = op π x - op π y := rfl

/-- `sym π` preserves subtraction. -/
@[simp] lemma sym_sub (x y : TrivialToeplitzZero π) : sym π (x - y) = sym π x - sym π y := rfl

/-- `op π` preserves multiplication. -/
@[simp] lemma op_mul (x y : TrivialToeplitzZero π) : op π (x * y) = op π x * op π y := rfl

/-- `sym π` preserves multiplication. -/
@[simp] lemma sym_mul (x y : TrivialToeplitzZero π) : sym π (x * y) = sym π x * sym π y := rfl

/-- `op π` preserves complex scalar multiplication. -/
@[simp] lemma op_smul (c : ℂ) (x : TrivialToeplitzZero π) : op π (c • x) = c • op π x := rfl

/-- `sym π` preserves complex scalar multiplication. -/
@[simp] lemma sym_smul (c : ℂ) (x : TrivialToeplitzZero π) : sym π (c • x) = c • sym π x := rfl

/-- `op π` preserves the $*$-involution. -/
@[simp] lemma op_star (x : TrivialToeplitzZero π) : op π (star x) = star (op π x) := rfl

/-- `sym π` preserves the $*$-involution. -/
@[simp] lemma sym_star (x : TrivialToeplitzZero π) : sym π (star x) = star (sym π x) := rfl

/-- Canonical Toeplitz lift $f \mapsto (T_f, f) \in \mathcal{T}_0(\pi)$. -/
noncomputable def lift (f : Suspension A) : TrivialToeplitzZero π :=
  mk π (toeplitzOp π (LoopCStar.ofSuspension A f)) f (by
    rw [sub_self]; exact zero_mem _)

/-- Ideal inclusion $\mathcal{K}_\pi(A) \hookrightarrow \mathcal{T}_0(\pi)$. -/
noncomputable def incl : CompactStabAlg π →⋆ₙₐ[ℂ] TrivialToeplitzZero π where
  toFun k := mk π (compactVal π k) 0 (by
    rw [map_zero, toeplitzOp_zero, sub_zero]; exact k.property)
  map_zero' := ext π rfl rfl
  map_add' _ _ := ext π rfl (zero_add _).symm
  map_smul' _ _ := ext π rfl (smul_zero _).symm
  map_mul' _ _ := ext π rfl (zero_mul _).symm
  map_star' _ := ext π rfl (star_zero _).symm

/-- Operator component of `TrivialToeplitzZero.incl π k`. -/
@[simp] lemma op_incl (k : CompactStabAlg π) :
    op π (incl π k) = compactVal π k := rfl

/-- Symbol component of `TrivialToeplitzZero.incl π k` vanishes. -/
@[simp] lemma sym_incl (k : CompactStabAlg π) :
    sym π (incl π k) = 0 := rfl

/-- Injectivity of the ideal inclusion $\mathcal{K}_\pi(A) \hookrightarrow \mathcal{T}_0(\pi)$. -/
theorem incl_injective : Function.Injective (incl π) := fun _ _ h ↦
  compactVal_injective π (congrArg (op π) h)

/-- Symbol quotient homomorphism $\mathcal{T}_0(\pi) \to^{\star} SA$. -/
def symHom : TrivialToeplitzZero π →⋆ₙₐ[ℂ] Suspension A where
  toFun := sym π
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- Application formula for `TrivialToeplitzZero.symHom π`. -/
@[simp] lemma symHom_apply (x : TrivialToeplitzZero π) : symHom π x = sym π x := rfl

/-- Surjectivity of the symbol quotient homomorphism $\mathcal{T}_0(\pi) \to^{\star} SA$. -/
theorem symHom_surjective : Function.Surjective (symHom π) :=
  fun f ↦ ⟨lift π f, rfl⟩

/-- Exactness of the nonunital Toeplitz extension
$0 \to \mathcal{K}_\pi(A) \to \mathcal{T}_0(\pi) \to SA \to 0$ at $\mathcal{T}_0(\pi)$. -/
theorem exact (x : TrivialToeplitzZero π) :
    symHom π x = 0 ↔ ∃ k : CompactStabAlg π, incl π k = x := by
  constructor
  · intro hx
    have hmem : op π x ∈ compactSubalgebra π := by
      have hx' := x.property
      change op π x - toeplitzOp π (LoopCStar.ofSuspension A (sym π x)) ∈
        compactSubalgebra π at hx'
      have hsym0 : sym π x = 0 := hx
      rw [hsym0, map_zero, toeplitzOp_zero, sub_zero] at hx'
      exact hx'
    exact ⟨compactMk π (op π x) hmem, ext π rfl hx.symm⟩
  · rintro ⟨k, rfl⟩
    rfl

/-- Non-vacuity: `TrivialToeplitzZero π` is nontrivial whenever `A` is nontrivial. -/
theorem nontrivial [Nontrivial A] : Nontrivial (TrivialToeplitzZero π) := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  let f : C(unitInterval, A) :=
    ⟨fun t ↦ (((t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) • a,
      (Complex.continuous_ofReal.comp
        (continuous_subtypeVal.mul (continuous_const.sub continuous_subtypeVal))).smul
        continuous_const⟩
  let g : Suspension A := Suspension.mk f
    (by change (((0 : ℝ) * (1 - (0 : ℝ)) : ℝ) : ℂ) • a = 0; simp)
    (by change (((1 : ℝ) * (1 - (1 : ℝ)) : ℝ) : ℂ) • a = 0; simp)
  refine ⟨⟨lift π g, 0, fun h ↦ ?_⟩⟩
  have hhalf : g.toContinuousMap ⟨1 / 2, by constructor <;> norm_num⟩ = 0 :=
    congrArg (fun x : Suspension A ↦ x.toContinuousMap ⟨1 / 2, by constructor <;> norm_num⟩)
      (congrArg (sym π) h)
  change ((((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) : ℝ) : ℂ)) • a = 0 at hhalf
  exact smul_ne_zero (by norm_num) ha hhalf

end TrivialToeplitzZero

end TrivialToeplitzDefs

/-! ### Section 2: Unital Unitization Unitary Lift & Halmos Index Formula -/

section HalmosIndex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Canonical lift of a unitary $u \in \mathcal{U}(\mathrm{M}_n(R))$ to
$\mathcal{U}(\mathrm{M}_n(R^{+1}))$ with entries $\mathrm{inl}(\delta_{ij}) +
\mathrm{inr}(u_{ij} - \delta_{ij})$, representing `(NK1.unitalEquiv R).symm (k1OfUnitary u)`. -/
noncomputable def unitalUnitizationLiftUnitary {R : Type*}
    [CStarAlgebra R]
    {n : ℕ} (u : unitary (CStarMatrix (Fin n) (Fin n) R)) :=
  mapMatrixUnitary n (unitizationUnitalEquiv R).symm.toStarAlgHom
    (⟨CStarMatrix.ofMatrix (Matrix.of fun i j ↦ (u.val i j, if i = j then (1 : ℂ) else 0)),
      by
        refine ⟨?_, ?_⟩
        · refine CStarMatrix.ext fun i j ↦ Prod.ext ?_ ?_
          · have h0 : (star u.val * u.val) i j = (1 : CStarMatrix (Fin n) (Fin n) R) i j :=
              congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm
                (Unitary.coe_star_mul_self u)) i) j
            rw [CStarMatrix.mul_apply, CStarMatrix.one_apply] at h0
            simp_rw [CStarMatrix.star_apply] at h0
            change (∑ k : Fin n, star (u.val k i, if k = i then (1 : ℂ) else 0) *
                (u.val k j, if k = j then (1 : ℂ) else 0)).1 =
              (if i = j then ((1 : R), (1 : ℂ)) else (0, 0)).1
            rw [Prod.fst_sum]
            simp only [Prod.fst_mul, Prod.fst_star]
            rw [h0]
            by_cases hij : i = j <;> simp [hij]
          · change (∑ k : Fin n, star (u.val k i, if k = i then (1 : ℂ) else 0) *
                (u.val k j, if k = j then (1 : ℂ) else 0)).2 =
              (if i = j then ((1 : R), (1 : ℂ)) else (0, 0)).2
            rw [Prod.snd_sum]
            simp only [Prod.snd_mul, Prod.snd_star]
            rw [Finset.sum_eq_single i]
            · by_cases hij : i = j <;> simp [hij]
            · intro k _ hki; simp [hki]
            · intro hi; exact absurd (Finset.mem_univ i) hi
        · refine CStarMatrix.ext fun i j ↦ Prod.ext ?_ ?_
          · have h0 : (u.val * star u.val) i j = (1 : CStarMatrix (Fin n) (Fin n) R) i j :=
              congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm
                (Unitary.coe_mul_star_self u)) i) j
            rw [CStarMatrix.mul_apply, CStarMatrix.one_apply] at h0
            simp_rw [CStarMatrix.star_apply] at h0
            change (∑ k : Fin n, (u.val i k, if i = k then (1 : ℂ) else 0) *
                star (u.val j k, if j = k then (1 : ℂ) else 0)).1 =
              (if i = j then ((1 : R), (1 : ℂ)) else (0, 0)).1
            rw [Prod.fst_sum]
            simp only [Prod.fst_mul, Prod.fst_star]
            rw [h0]
            by_cases hij : i = j <;> simp [hij]
          · change (∑ k : Fin n, (u.val i k, if i = k then (1 : ℂ) else 0) *
                star (u.val j k, if j = k then (1 : ℂ) else 0)).2 =
              (if i = j then ((1 : R), (1 : ℂ)) else (0, 0)).2
            rw [Prod.snd_sum]
            simp only [Prod.snd_mul, Prod.snd_star]
            rw [Finset.sum_eq_single i]
            · by_cases hij : i = j <;> simp [hij, Ne.symm]
            · intro k _ hki; simp [Ne.symm hki]
            · intro hi; exact absurd (Finset.mem_univ i) hi⟩ :
      unitary (CStarMatrix (Fin n) (Fin n) (R × ℂ)))

/-- Entrywise formula for `unitalUnitizationLiftUnitary u` in `Unitization ℂ R`. -/
lemma unitalUnitizationLiftUnitary_apply {R : Type*} [CStarAlgebra R]
    {n : ℕ} (u : unitary (CStarMatrix (Fin n) (Fin n) R)) (i j : Fin n) :
    (unitalUnitizationLiftUnitary u).val i j =
      Unitization.inl (if i = j then (1 : ℂ) else 0) +
        Unitization.inr (u.val i j - (if i = j then (1 : R) else 0)) := by
  change (unitizationUnitalEquiv R).symm (u.val i j, if i = j then (1 : ℂ) else 0) = _
  rw [unitizationUnitalEquiv_symm_apply]
  by_cases hij : i = j <;> simp [hij]

/-- The $K_1$-class of `unitalUnitizationLiftUnitary u` agrees with the inverse unital
identification `(NK1.unitalEquiv R).symm (k1OfUnitary u)`. -/
lemma k1OfUnitary_unitalUnitizationLiftUnitary {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    {n : ℕ} (u : unitary (CStarMatrix (Fin n) (Fin n) R)) :
    k1OfUnitary (unitalUnitizationLiftUnitary u) =
      (NK1.unitalEquiv R).symm (k1OfUnitary u) := by
  apply (NK1.unitalEquiv R).injective
  rw [(NK1.unitalEquiv R).apply_symm_apply]
  change K1Group.map (StarAlgHom.fst ℂ R ℂ)
      (K1Group.map (unitizationUnitalEquiv R).toStarAlgHom
        (k1OfUnitary (unitalUnitizationLiftUnitary u))) = k1OfUnitary u
  rw [K1Group.map_k1OfUnitary, K1Group.map_k1OfUnitary]
  congr 1
  refine Subtype.ext (CStarMatrix.ext fun i j ↦ ?_)
  change (unitizationUnitalEquiv R ((unitalUnitizationLiftUnitary u).val i j)).1 = u.val i j
  rw [unitalUnitizationLiftUnitary_apply, unitizationUnitalEquiv_apply]
  simp only [Unitization.snd_add, Unitization.snd_inl, zero_add, Unitization.snd_inr,
    Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr, add_zero]
  by_cases hij : i = j <;> simp [hij]

/-- Naturality of `unitalUnitizationLiftUnitary` with respect to a unital $*$-homomorphism
$\varphi : R \to_{\star a} S$. -/
lemma mapMatrixUnitary_unitalUnitizationLift {R S : Type*} [CStarAlgebra R] [CStarAlgebra S]
    (φ : R →⋆ₐ[ℂ] S) {n : ℕ} (u : unitary (CStarMatrix (Fin n) (Fin n) R)) :
    mapMatrixUnitary n (Unitization.starMap φ.toNonUnitalStarAlgHom)
        (unitalUnitizationLiftUnitary u) =
      unitalUnitizationLiftUnitary (mapMatrixUnitary n φ u) := by
  refine Subtype.ext (CStarMatrix.ext fun i j ↦ ?_)
  change Unitization.starMap φ.toNonUnitalStarAlgHom ((unitalUnitizationLiftUnitary u).val i j) =
    (unitalUnitizationLiftUnitary (mapMatrixUnitary n φ u)).val i j
  rw [unitalUnitizationLiftUnitary_apply, unitalUnitizationLiftUnitary_apply,
    map_add, Unitization.starMap_inl, Unitization.starMap_inr]
  congr 1
  change Unitization.inr (φ (u.val i j - if i = j then (1 : R) else 0)) =
    Unitization.inr (φ (u.val i j) - if i = j then (1 : S) else 0)
  by_cases hij : i = j <;> simp [hij, map_sub]

/-- Compatibility of `unitalUnitizationLiftUnitary` with forming the block-diagonal unitary
$\mathrm{diag}(u, u^{-1})$. -/
lemma blockDiagUnitary_unitalUnitizationLift {R : Type*} [CStarAlgebra R]
    {n : ℕ} (u : unitary (CStarMatrix (Fin n) (Fin n) R)) :
    blockDiagUnitary (unitalUnitizationLiftUnitary u) (unitalUnitizationLiftUnitary u)⁻¹ =
      unitalUnitizationLiftUnitary (blockDiagUnitary u u⁻¹) := by
  refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
  refine Fin.addCases (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b)
    (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b) a
  · rw [blockDiagUnitary_castAdd_castAdd, unitalUnitizationLiftUnitary_apply,
      unitalUnitizationLiftUnitary_apply, blockDiagUnitary_castAdd_castAdd]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : Fin.castAdd n i ≠ Fin.castAdd n j := fun h ↦
        hij (Fin.ext (by simpa using congrArg Fin.val h))
      simp only [hij, hne, ↓reduceIte, sub_zero, Unitization.inl_zero, zero_add]
  · rw [blockDiagUnitary_castAdd_natAdd, unitalUnitizationLiftUnitary_apply,
      blockDiagUnitary_castAdd_natAdd]
    have hne : Fin.castAdd n i ≠ Fin.natAdd n j := fun h ↦ by
      have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
    simp only [hne, ↓reduceIte, sub_zero, Unitization.inl_zero, Unitization.inr_zero, add_zero]
  · rw [blockDiagUnitary_natAdd_castAdd, unitalUnitizationLiftUnitary_apply,
      blockDiagUnitary_natAdd_castAdd]
    have hne : Fin.natAdd n i ≠ Fin.castAdd n j := fun h ↦ by
      have := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castAdd] at this; omega
    simp only [hne, ↓reduceIte, sub_zero, Unitization.inl_zero, Unitization.inr_zero, add_zero]
  · rw [blockDiagUnitary_natAdd_natAdd, unitalUnitizationLiftUnitary_apply,
      blockDiagUnitary_natAdd_natAdd]
    change (star (unitalUnitizationLiftUnitary u).val) i j =
      Unitization.inl (if Fin.natAdd n i = Fin.natAdd n j then (1 : ℂ) else 0) +
        Unitization.inr ((star u.val) i j -
          if Fin.natAdd n i = Fin.natAdd n j then (1 : R) else 0)
    rw [CStarMatrix.star_apply, CStarMatrix.star_apply, unitalUnitizationLiftUnitary_apply,
      star_add, ← Unitization.inl_star, ← Unitization.inr_star, star_sub]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      have hne : Fin.natAdd n i ≠ Fin.natAdd n j := fun h ↦
        hij (Fin.ext (by simpa using congrArg Fin.val h))
      simp only [hji, hne, ↓reduceIte, sub_zero, star_zero, Unitization.inl_zero, zero_add]

private lemma toeplitzOp_bottUnitary_entry {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (π : R →⋆ₐ[ℂ] (H →L[ℂ] H)) {n : ℕ} (p : Matrix (Fin n) (Fin n) R)
    (hp : IsStarProjection p) (i j : Fin n) :
    toeplitzOp (toNonUnitalRep π)
        (UnitalLoop.toLoopCStar R ((bottUnitary p hp).val i j)) =
      diagRp (toNonUnitalRep π) ((if i = j then (1 : R) else 0) - p i j) +
        hilbertShift H * diagRp (toNonUnitalRep π) (p i j) := by
  have hloop : UnitalLoop.toLoopCStar R ((bottUnitary p hp).val i j) =
      LoopCStar.const R ((if i = j then (1 : R) else 0) - p i j) + phaseMulConst (p i j) := by
    refine LoopCStar.ext fun t ↦ ?_
    change ((bottUnitary p hp).val i j).toContinuousMap t =
      ((if i = j then (1 : R) else 0) - p i j) + circlePhase (t : ℝ) • p i j
    rw [bottUnitary_apply]
  rw [hloop, toeplitzOp_add, toeplitzOp_const, toeplitzOp_phaseMulConst]

private lemma k0OfProj_finBlockDiag_zero_right {S : Type*} [Ring S] [StarRing S] {n : ℕ}
    (q : Matrix (Fin n) (Fin n) S) (hq : IsStarProjection q) :
    StarProjection.k0OfProj (Matrix.finBlockDiag q (0 : Matrix (Fin n) (Fin n) S))
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hq (.zero _)) =
      StarProjection.k0OfProj q hq := by
  change StarProjection.toOrderedK0
      (StarProjection.ProjectionMonoid.ofProj q hq +
        StarProjection.ProjectionMonoid.ofProj (0 : Matrix (Fin n) (Fin n) S) (.zero _)) = _
  simp [StarProjection.ProjectionMonoid.ofProj_zero, StarProjection.k0OfProj_def]

/-- Toeplitz lift matrix $V \in \mathrm{M}_n(\mathcal{T}(\pi))$ of the Bott unitary
$u = \mathrm{bottUnitary}\, p$. -/
private noncomputable def bottToeplitzMat {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (π : R →⋆ₐ[ℂ] (H →L[ℂ] H)) {n : ℕ} (p : Matrix (Fin n) (Fin n) R)
    (hp : IsStarProjection p) : Matrix (Fin n) (Fin n) (TrivialToeplitz π) :=
  Matrix.of fun i j ↦ TrivialToeplitz.lift π ((bottUnitary p hp).val i j)

private lemma proj_one_sub_mul_one_sub_entry {R : Type*} [Ring R] {n : ℕ}
    {p : Matrix (Fin n) (Fin n) R} (hp : p * p = p) (i j : Fin n) :
    ∑ k : Fin n, ((if i = k then (1 : R) else 0) - p i k) *
        ((if k = j then (1 : R) else 0) - p k j) =
      (if i = j then (1 : R) else 0) - p i j := by
  have h : (1 - p) * (1 - p) = 1 - p := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, hp]
    abel
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h i) j

private lemma proj_one_sub_mul_entry {R : Type*} [Ring R] {n : ℕ}
    {p : Matrix (Fin n) (Fin n) R} (hp : p * p = p) (i j : Fin n) :
    ∑ k : Fin n, ((if i = k then (1 : R) else 0) - p i k) * p k j = 0 := by
  have h : (1 - p) * p = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hp, sub_self]
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h i) j

private lemma proj_mul_one_sub_entry {R : Type*} [Ring R] {n : ℕ}
    {p : Matrix (Fin n) (Fin n) R} (hp : p * p = p) (i j : Fin n) :
    ∑ k : Fin n, p i k * ((if k = j then (1 : R) else 0) - p k j) = 0 := by
  have h : p * (1 - p) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hp, sub_self]
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h i) j

private lemma bottToeplitzMat_star_mul_self {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (π : R →⋆ₐ[ℂ] (H →L[ℂ] H)) {n : ℕ} (p : Matrix (Fin n) (Fin n) R)
    (hp : IsStarProjection p) :
    (bottToeplitzMat π p hp)ᴴ * bottToeplitzMat π p hp = 1 := by
  let π' := toNonUnitalRep π
  set u := bottUnitary p hp
  have hp_sq : p * p = p := hp.isIdempotentElem.eq
  have hp_star : pᴴ = p := hp.isSelfAdjoint.star_eq
  have hp_entry_star : ∀ i j : Fin n, star (p i j) = p j i := fun i j ↦
    congrFun (congrFun hp_star j) i
  have hp_mul_sum : ∀ i j : Fin n, ∑ k : Fin n, p i k * p k j = p i j := fun i j ↦
    congrFun (congrFun hp_sq i) j
  refine Matrix.ext fun i j ↦ TrivialToeplitz.ext π ?_ ?_
  · change TrivialToeplitz.opHom π
        (((bottToeplitzMat π p hp)ᴴ * bottToeplitzMat π p hp) i j) =
      TrivialToeplitz.opHom π ((1 : Matrix (Fin n) (Fin n) (TrivialToeplitz π)) i j)
    rw [Matrix.mul_apply, Matrix.one_apply, map_sum, apply_ite (TrivialToeplitz.opHom π),
      map_one, map_zero]
    simp only [map_mul, Matrix.conjTranspose_apply, map_star, TrivialToeplitz.opHom_apply,
      bottToeplitzMat, Matrix.of_apply, TrivialToeplitz.lift, TrivialToeplitz.op_mk]
    have hterm : ∀ k : Fin n,
        star (toeplitzOp π' (UnitalLoop.toLoopCStar R ((bottUnitary p hp).val k i))) *
          toeplitzOp π' (UnitalLoop.toLoopCStar R ((bottUnitary p hp).val k j)) =
        diagRp π' (((if i = k then (1 : R) else 0) - p i k) *
            ((if k = j then (1 : R) else 0) - p k j) + p i k * p k j) +
          hilbertShift H * diagRp π' (((if i = k then (1 : R) else 0) - p i k) * p k j) +
          star (hilbertShift H) *
            diagRp π' (p i k * ((if k = j then (1 : R) else 0) - p k j)) := fun k ↦ by
      rw [toeplitzOp_bottUnitary_entry π p hp k i, toeplitzOp_bottUnitary_entry π p hp k j,
        star_add, star_mul, ← map_star, ← map_star]
      have hst1 : star ((if k = i then (1 : R) else 0) - p k i) =
          (if i = k then (1 : R) else 0) - p i k := by
        rw [star_sub, hp_entry_star]
        by_cases hik : i = k
        · subst hik; simp
        · have hki : k ≠ i := Ne.symm hik; simp [hik, hki]
      rw [hst1, hp_entry_star]
      set a := (if i = k then (1 : R) else 0) - p i k
      set b := (if k = j then (1 : R) else 0) - p k j
      set S := hilbertShift H
      rw [add_mul, mul_add, mul_add]
      have h1 : diagRp π' a * diagRp π' b = diagRp π' (a * b) := (map_mul _ _ _).symm
      have h2 : diagRp π' a * (S * diagRp π' (p k j)) = S * diagRp π' (a * p k j) := by
        rw [← mul_assoc, ← hilbertShift_comm_diagRep, mul_assoc, ← map_mul]
      have h3 : diagRp π' (p i k) * star S * diagRp π' b =
          star S * diagRp π' (p i k * b) := by
        rw [← star_hilbertShift_comm_diagRep, mul_assoc, ← map_mul]
      have h4 : diagRp π' (p i k) * star S * (S * diagRp π' (p k j)) =
          diagRp π' (p i k * p k j) := by
        rw [mul_assoc, ← mul_assoc (star S), star_hilbertShift_mul_self, one_mul, ← map_mul]
      rw [h1, h2, h3, h4, map_add]
      abel
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← map_sum, ← Finset.mul_sum,
      ← map_sum, ← Finset.mul_sum, ← map_sum]
    have hs1 : ∑ k : Fin n, (((if i = k then (1 : R) else 0) - p i k) *
        ((if k = j then (1 : R) else 0) - p k j) + p i k * p k j) =
        if i = j then (1 : R) else 0 := by
      rw [Finset.sum_add_distrib, proj_one_sub_mul_one_sub_entry hp_sq, hp_mul_sum, sub_add_cancel]
    rw [hs1, proj_one_sub_mul_entry hp_sq, proj_mul_one_sub_entry hp_sq, map_zero, mul_zero,
      add_zero, mul_zero, add_zero]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; exact diagRep_toNonUnitalRep_one π
    · simp [hij]
  · change TrivialToeplitz.symHom π
        (((bottToeplitzMat π p hp)ᴴ * bottToeplitzMat π p hp) i j) =
      TrivialToeplitz.symHom π ((1 : Matrix (Fin n) (Fin n) (TrivialToeplitz π)) i j)
    rw [Matrix.mul_apply, Matrix.one_apply, map_sum, apply_ite (TrivialToeplitz.symHom π),
      map_one, map_zero]
    simp only [map_mul, Matrix.conjTranspose_apply, map_star, TrivialToeplitz.symHom_apply,
      bottToeplitzMat, Matrix.of_apply, TrivialToeplitz.lift, TrivialToeplitz.sym_mk]
    have h0 : (star u.val * u.val) i j =
        (1 : CStarMatrix (Fin n) (Fin n) (UnitalLoop R)) i j :=
      congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_star_mul_self u)) i) j
    rw [CStarMatrix.mul_apply, CStarMatrix.one_apply] at h0
    simp_rw [CStarMatrix.star_apply] at h0
    exact h0

private lemma one_sub_bottToeplitzMat_mul_star {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (π : R →⋆ₐ[ℂ] (H →L[ℂ] H)) {n : ℕ} (p : Matrix (Fin n) (Fin n) R)
    (hp : IsStarProjection p) :
    1 - bottToeplitzMat π p hp * (bottToeplitzMat π p hp)ᴴ =
      (p.map (compactTopLeft (toNonUnitalRep π))).map (TrivialToeplitz.incl π) := by
  let π' := toNonUnitalRep π
  set u := bottUnitary p hp
  set V := bottToeplitzMat π p hp
  have hp_sq : p * p = p := hp.isIdempotentElem.eq
  have hp_star : pᴴ = p := hp.isSelfAdjoint.star_eq
  have hp_entry_star : ∀ i j : Fin n, star (p i j) = p j i := fun i j ↦
    congrFun (congrFun hp_star j) i
  have hp_mul_sum : ∀ i j : Fin n, ∑ k : Fin n, p i k * p k j = p i j := fun i j ↦
    congrFun (congrFun hp_sq i) j
  refine Matrix.ext fun i j ↦ TrivialToeplitz.ext π ?_ ?_
  · change TrivialToeplitz.opHom π ((1 - V * Vᴴ) i j) =
      compactVal π' (compactTopLeft π' (p i j))
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, map_sub, map_sum,
      apply_ite (TrivialToeplitz.opHom π), map_one, map_zero]
    simp only [map_mul, Matrix.conjTranspose_apply, map_star, TrivialToeplitz.opHom_apply, V,
      bottToeplitzMat, Matrix.of_apply, TrivialToeplitz.lift, TrivialToeplitz.op_mk]
    have hterm : ∀ k : Fin n,
        toeplitzOp π' (UnitalLoop.toLoopCStar R ((bottUnitary p hp).val i k)) *
          star (toeplitzOp π' (UnitalLoop.toLoopCStar R ((bottUnitary p hp).val j k))) =
        diagRp π' (((if i = k then (1 : R) else 0) - p i k) *
            ((if k = j then (1 : R) else 0) - p k j)) +
          hilbertShift H * star (hilbertShift H) * diagRp π' (p i k * p k j) +
          hilbertShift H * diagRp π' (p i k * ((if k = j then (1 : R) else 0) - p k j)) +
          star (hilbertShift H) *
            diagRp π' (((if i = k then (1 : R) else 0) - p i k) * p k j) := fun k ↦ by
      rw [toeplitzOp_bottUnitary_entry π p hp i k, toeplitzOp_bottUnitary_entry π p hp j k,
        star_add, star_mul, ← map_star, ← map_star]
      have hst1 : star ((if j = k then (1 : R) else 0) - p j k) =
          (if k = j then (1 : R) else 0) - p k j := by
        rw [star_sub, hp_entry_star]
        by_cases hkj : k = j
        · subst hkj; simp
        · have hjk : j ≠ k := Ne.symm hkj; simp [hkj, hjk]
      rw [hst1, hp_entry_star]
      set a := (if i = k then (1 : R) else 0) - p i k
      set b := (if k = j then (1 : R) else 0) - p k j
      set S := hilbertShift H
      rw [add_mul, mul_add, mul_add]
      have h1 : diagRp π' a * diagRp π' b = diagRp π' (a * b) := (map_mul _ _ _).symm
      have h2 : diagRp π' a * (diagRp π' (p k j) * star S) =
          star S * diagRp π' (a * p k j) := by
        rw [← mul_assoc, ← map_mul, star_hilbertShift_comm_diagRep]
      have h3 : S * diagRp π' (p i k) * diagRp π' b = S * diagRp π' (p i k * b) := by
        rw [mul_assoc, ← map_mul]
      have h4 : S * diagRp π' (p i k) * (diagRp π' (p k j) * star S) =
          S * star S * diagRp π' (p i k * p k j) := by
        rw [mul_assoc, ← mul_assoc (diagRp π' (p i k)), ← map_mul,
          ← star_hilbertShift_comm_diagRep, ← mul_assoc]
      rw [h1, h2, h3, h4]
      abel
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← map_sum, ← Finset.mul_sum, ← map_sum, ← Finset.mul_sum, ← map_sum,
      ← Finset.mul_sum, ← map_sum]
    rw [proj_one_sub_mul_one_sub_entry hp_sq, proj_one_sub_mul_entry hp_sq,
      proj_mul_one_sub_entry hp_sq, hp_mul_sum i j, map_zero, mul_zero, add_zero, mul_zero,
      add_zero, hilbertShift_mul_star, sub_mul, one_mul, map_sub]
    have hdiagδ : diagRp π' (if i = j then (1 : R) else 0) =
        if i = j then (1 : HilbertSeq H →L[ℂ] HilbertSeq H) else 0 := by
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; exact diagRep_toNonUnitalRep_one π
      · simp [hij]
    rw [hdiagδ]
    have htop : ((coordIncl H 0).comp (coordEval H 0)) * diagRp π' (p i j) =
        compactVal π' (compactTopLeft π' (p i j)) := by
      rw [compactVal_compactTopLeft]
      ext ξ k
      change ((coordIncl H 0) ((coordEval H 0) (diagRp π' (p i j) ξ))) k = _
      simp only [ContinuousLinearMap.comp_apply, coordEval_apply, diagRp_apply]
    rw [← htop]
    abel
  · change TrivialToeplitz.symHom π ((1 - V * Vᴴ) i j) = 0
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, map_sub, map_sum,
      apply_ite (TrivialToeplitz.symHom π), map_one, map_zero]
    simp only [map_mul, Matrix.conjTranspose_apply, map_star, TrivialToeplitz.symHom_apply, V,
      bottToeplitzMat, Matrix.of_apply, TrivialToeplitz.lift, TrivialToeplitz.sym_mk]
    have h0 : (u.val * star u.val) i j =
        (1 : CStarMatrix (Fin n) (Fin n) (UnitalLoop R)) i j :=
      congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_mul_star_self u)) i) j
    rw [CStarMatrix.mul_apply, CStarMatrix.one_apply] at h0
    simp_rw [CStarMatrix.star_apply] at h0
    rw [show (∑ k : Fin n, (bottUnitary p hp).val i k * star ((bottUnitary p hp).val j k)) =
        if i = j then (1 : UnitalLoop R) else 0 from h0, sub_self]

/-- Halmos unitary matrix $W_0 = \begin{pmatrix} V & 1 - VV^* \\ 0 & V^* \end{pmatrix}$ in
$\mathrm{M}_{n+n}(\mathcal{T}(\pi))$. -/
private noncomputable def halmosBottMat {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (π : R →⋆ₐ[ℂ] (H →L[ℂ] H)) {n : ℕ} (p : Matrix (Fin n) (Fin n) R)
    (hp : IsStarProjection p) : Matrix (Fin (n + n)) (Fin (n + n)) (TrivialToeplitz π) :=
  let V := bottToeplitzMat π p hp
  (Matrix.fromBlocks V (1 - V * Vᴴ) 0 Vᴴ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

private noncomputable def halmosBottUnitary {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (π : R →⋆ₐ[ℂ] (H →L[ℂ] H)) {n : ℕ} (p : Matrix (Fin n) (Fin n) R)
    (hp : IsStarProjection p) :
    unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) (TrivialToeplitz π)) :=
  ⟨CStarMatrix.ofMatrix (halmosBottMat π p hp), by
    set V := bottToeplitzMat π p hp
    set P_def : Matrix (Fin n) (Fin n) (TrivialToeplitz π) := 1 - V * Vᴴ
    have hV_star_V : Vᴴ * V = 1 := bottToeplitzMat_star_mul_self π p hp
    have hP_star : P_defᴴ = P_def := by
      simp [P_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
    have hP_sq : P_def * P_def = P_def := by
      calc (1 - V * Vᴴ) * (1 - V * Vᴴ)
          = 1 - V * Vᴴ - V * Vᴴ + V * (Vᴴ * V) * Vᴴ := by noncomm_ring
        _ = 1 - V * Vᴴ := by rw [hV_star_V, Matrix.mul_one]; abel
    have hVstar_P : Vᴴ * P_def = 0 := by
      calc Vᴴ * (1 - V * Vᴴ) = Vᴴ - (Vᴴ * V) * Vᴴ := by noncomm_ring
        _ = 0 := by rw [hV_star_V, Matrix.one_mul, sub_self]
    have hP_V : P_def * V = 0 := by
      calc (1 - V * Vᴴ) * V = V - V * (Vᴴ * V) := by noncomm_ring
        _ = 0 := by rw [hV_star_V, Matrix.mul_one, sub_self]
    have hmul_sub : ∀ A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (TrivialToeplitz π),
        A.submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
          B.submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
        (A * B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := fun A B ↦
      Matrix.submatrix_mul_equiv A B finSumFinEquiv.symm finSumFinEquiv.symm
        finSumFinEquiv.symm
    have h1_sub : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (TrivialToeplitz π)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm = 1 :=
      Matrix.submatrix_one_equiv finSumFinEquiv.symm
    have hW0_star : (halmosBottMat π p hp)ᴴ =
        (Matrix.fromBlocks Vᴴ 0 P_def V).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      change ((Matrix.fromBlocks V P_def 0 Vᴴ).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm)ᴴ = _
      rw [Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose, hP_star,
        Matrix.conjTranspose_zero, Matrix.conjTranspose_conjTranspose]
    refine ⟨?_, ?_⟩
    · change CStarMatrix.ofMatrix ((halmosBottMat π p hp)ᴴ * halmosBottMat π p hp) =
        CStarMatrix.ofMatrix 1
      congr 1
      rw [hW0_star]
      change (Matrix.fromBlocks Vᴴ 0 P_def V).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
          (Matrix.fromBlocks V P_def 0 Vᴴ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm = 1
      rw [hmul_sub, Matrix.fromBlocks_multiply]
      have hbl : Matrix.fromBlocks (Vᴴ * V + 0 * 0) (Vᴴ * P_def + 0 * Vᴴ)
          (P_def * V + V * 0) (P_def * P_def + V * Vᴴ) = 1 := by
        have hsum : P_def + V * Vᴴ = 1 := by dsimp [P_def]; abel
        simp only [hV_star_V, hVstar_P, hP_V, hP_sq, Matrix.zero_mul, Matrix.mul_zero,
          add_zero, hsum, Matrix.fromBlocks_one]
      rw [hbl, h1_sub]
    · change CStarMatrix.ofMatrix (halmosBottMat π p hp * (halmosBottMat π p hp)ᴴ) =
        CStarMatrix.ofMatrix 1
      congr 1
      rw [hW0_star]
      change (Matrix.fromBlocks V P_def 0 Vᴴ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
          (Matrix.fromBlocks Vᴴ 0 P_def V).submatrix finSumFinEquiv.symm finSumFinEquiv.symm = 1
      rw [hmul_sub, Matrix.fromBlocks_multiply]
      have hbl : Matrix.fromBlocks (V * Vᴴ + P_def * P_def) (V * 0 + P_def * V)
          (0 * Vᴴ + Vᴴ * P_def) (0 * 0 + Vᴴ * V) = 1 := by
        have hsum : V * Vᴴ + P_def = 1 := by dsimp [P_def]; abel
        simp only [hV_star_V, hVstar_P, hP_V, hP_sq, Matrix.zero_mul, Matrix.mul_zero,
          zero_add, add_zero, hsum, Matrix.fromBlocks_one]
      rw [hbl, h1_sub]⟩

private lemma mapMatrixUnitary_symHom_halmosBottUnitary {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (π : R →⋆ₐ[ℂ] (H →L[ℂ] H)) {n : ℕ} (p : Matrix (Fin n) (Fin n) R)
    (hp : IsStarProjection p) :
    mapMatrixUnitary (n + n) (TrivialToeplitz.symHom π) (halmosBottUnitary π p hp) =
      blockDiagUnitary (bottUnitary p hp) (bottUnitary p hp)⁻¹ := by
  set V := bottToeplitzMat π p hp
  set u := bottUnitary p hp
  set q₀ := p.map (compactTopLeft (toNonUnitalRep π))
  have hV_V_star := one_sub_bottToeplitzMat_mul_star π p hp
  have hP_sym : ∀ i j : Fin n, TrivialToeplitz.sym π ((1 - V * Vᴴ) i j) = 0 := fun i j ↦ by
    have h := congrFun (congrFun hV_V_star i) j
    rw [h]; exact TrivialToeplitz.sym_incl π (q₀ i j)
  refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
  refine Fin.addCases (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b)
    (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b) a
  · change TrivialToeplitz.sym π (halmosBottMat π p hp (Fin.castAdd n i) (Fin.castAdd n j)) =
      (blockDiagUnitary u u⁻¹).val (Fin.castAdd n i) (Fin.castAdd n j)
    rw [blockDiagUnitary_castAdd_castAdd, halmosBottMat, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castAdd,
      Matrix.fromBlocks_apply₁₁]
    rfl
  · change TrivialToeplitz.sym π (halmosBottMat π p hp (Fin.castAdd n i) (Fin.natAdd n j)) =
      (blockDiagUnitary u u⁻¹).val (Fin.castAdd n i) (Fin.natAdd n j)
    rw [blockDiagUnitary_castAdd_natAdd, halmosBottMat, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Matrix.fromBlocks_apply₁₂]
    exact hP_sym i j
  · change TrivialToeplitz.sym π (halmosBottMat π p hp (Fin.natAdd n i) (Fin.castAdd n j)) =
      (blockDiagUnitary u u⁻¹).val (Fin.natAdd n i) (Fin.castAdd n j)
    rw [blockDiagUnitary_natAdd_castAdd, halmosBottMat, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, TrivialToeplitz.sym_zero]
  · change TrivialToeplitz.sym π (halmosBottMat π p hp (Fin.natAdd n i) (Fin.natAdd n j)) =
      (blockDiagUnitary u u⁻¹).val (Fin.natAdd n i) (Fin.natAdd n j)
    rw [blockDiagUnitary_natAdd_natAdd, halmosBottMat, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd,
      Matrix.fromBlocks_apply₂₂, Matrix.conjTranspose_apply, TrivialToeplitz.sym_star]
    change star (u.val j i) = (star u.val) i j
    exact CStarMatrix.star_apply.symm

private lemma halmosBottMat_conj_stdScalarProj {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (π : R →⋆ₐ[ℂ] (H →L[ℂ] H)) {n : ℕ} (p : Matrix (Fin n) (Fin n) R)
    (hp : IsStarProjection p) :
    halmosBottMat π p hp * stdScalarProj (TrivialToeplitz π) (n + n) n *
        (halmosBottMat π p hp)ᴴ =
      stdScalarProj (TrivialToeplitz π) (n + n) n -
        (Matrix.finBlockDiag (p.map (compactTopLeft (toNonUnitalRep π)))
          (0 : Matrix (Fin n) (Fin n) (CompactStabAlg (toNonUnitalRep π)))).map
          (TrivialToeplitz.incl π) := by
  set V := bottToeplitzMat π p hp
  set P_def : Matrix (Fin n) (Fin n) (TrivialToeplitz π) := 1 - V * Vᴴ
  have hV_V_star := one_sub_bottToeplitzMat_mul_star π p hp
  have hP_star : P_defᴴ = P_def := by
    simp [P_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  have hmul_sub : ∀ A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (TrivialToeplitz π),
      A.submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
        B.submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
      (A * B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := fun A B ↦
    Matrix.submatrix_mul_equiv A B finSumFinEquiv.symm finSumFinEquiv.symm
      finSumFinEquiv.symm
  have hP0_sub : stdScalarProj (TrivialToeplitz π) (n + n) n =
      (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) (TrivialToeplitz π)) 0 0 0).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    rw [← stdScalarProj_add_finBlockDiag]
    refine Matrix.ext fun a b ↦ ?_
    refine Fin.addCases (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b)
      (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b) a
    · rw [Matrix.finBlockDiag_castAdd_castAdd, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castAdd,
        Matrix.fromBlocks_apply₁₁]
    · rw [Matrix.finBlockDiag_castAdd_natAdd, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    · rw [Matrix.finBlockDiag_natAdd_castAdd, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · rw [Matrix.finBlockDiag_natAdd_natAdd, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
  have hW0_star : (halmosBottMat π p hp)ᴴ =
      (Matrix.fromBlocks Vᴴ 0 P_def V).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    change ((Matrix.fromBlocks V P_def 0 Vᴴ).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm)ᴴ = _
    rw [Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose, hP_star,
      Matrix.conjTranspose_zero, Matrix.conjTranspose_conjTranspose]
  have hdiag_q0 :
      (Matrix.finBlockDiag (p.map (compactTopLeft (toNonUnitalRep π)))
        (0 : Matrix (Fin n) (Fin n) (CompactStabAlg (toNonUnitalRep π)))).map
        (TrivialToeplitz.incl π) =
      (Matrix.fromBlocks P_def 0 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    refine Matrix.ext fun a b ↦ ?_
    refine Fin.addCases (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b)
      (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b) a
    · rw [Matrix.map_apply, Matrix.finBlockDiag_castAdd_castAdd, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castAdd,
        Matrix.fromBlocks_apply₁₁]
      exact (congrFun (congrFun hV_V_star i) j).symm
    · rw [Matrix.map_apply, Matrix.finBlockDiag_castAdd_natAdd, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, map_zero]
    · rw [Matrix.map_apply, Matrix.finBlockDiag_natAdd_castAdd, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, map_zero]
    · rw [Matrix.map_apply, Matrix.finBlockDiag_natAdd_natAdd, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.zero_apply, map_zero]
  rw [hP0_sub, hW0_star, hdiag_q0]
  change (Matrix.fromBlocks V P_def 0 Vᴴ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
      (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) (TrivialToeplitz π)) 0 0 0).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm *
      (Matrix.fromBlocks Vᴴ 0 P_def V).submatrix finSumFinEquiv.symm finSumFinEquiv.symm = _
  rw [hmul_sub, hmul_sub, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  change _ = (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) (TrivialToeplitz π)) 0 0 0 -
      Matrix.fromBlocks P_def 0 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  congr 1
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  refine Matrix.ext fun a b ↦ ?_
  rcases a with i | i <;> rcases b with j | j
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.sub_apply, P_def]; abel
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.sub_apply, Matrix.zero_apply, sub_zero]
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.sub_apply, Matrix.zero_apply, sub_zero]
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.zero_apply, sub_zero]

private lemma stdScalarProj_apply' (S : Type*) [Semiring S] (N k : ℕ) (a b : Fin N) :
    stdScalarProj S N k a b = if a = b then (if a.val < k then (1 : S) else 0) else 0 :=
  Matrix.diagonal_apply (fun i : Fin N ↦ if i.val < k then (1 : S) else 0) a b

/-- **Halmos lift index formula on `TrivialToeplitz π`**: for any unital $*$-representation
$\pi : R \to_{\star a} \mathcal{B}(H)$ and any $x \in K_0(R)$, the connecting index map of
$0 \to \mathcal{K}_\pi(R) \to \mathcal{T}(\pi) \to \mathrm{UnitalLoop}\, R \to 0$ sends the
Bott class of $x$ to the negative of the compact-stabilization pushforward of $x$. -/
theorem indexHom_trivialToeplitz_unitalBottLoop {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (π : R →⋆ₐ[ℂ] (H →L[ℂ] H)) (x : StarProjection.OrderedK0 R) :
    indexHom (TrivialToeplitz.incl_injective π) (TrivialToeplitz.symHom_surjective π)
        (TrivialToeplitz.exact π)
        ((NK1.unitalEquiv (UnitalLoop R)).symm (unitalBottLoop R x)) =
      -NK0.map (compactTopLeft (toNonUnitalRep π)) ((NK0.unitalEquiv R).symm x) := by
  let lhs : StarProjection.OrderedK0 R →+ NK0 (CompactStabAlg (toNonUnitalRep π)) :=
    (indexHom (TrivialToeplitz.incl_injective π) (TrivialToeplitz.symHom_surjective π)
      (TrivialToeplitz.exact π)).comp
      ((NK1.unitalEquiv (UnitalLoop R)).symm.toAddMonoidHom.comp (unitalBottLoop R))
  let rhs : StarProjection.OrderedK0 R →+ NK0 (CompactStabAlg (toNonUnitalRep π)) :=
    -((NK0.map (compactTopLeft (toNonUnitalRep π))).comp
      (NK0.unitalEquiv R).symm.toAddMonoidHom)
  suffices hhom : lhs = rhs from DFunLike.congr_fun hhom x
  refine StarProjection.OrderedK0.hom_ext fun y ↦
    StarProjection.ProjectionMonoid.ind (fun P ↦ ?_) y
  set n := P.size
  set p := P.proj
  have hp : IsStarProjection p := P.isStarProjection
  let π' := toNonUnitalRep π
  set u := bottUnitary p hp
  set q₀ : Matrix (Fin n) (Fin n) (CompactStabAlg π') := p.map (compactTopLeft π')
  have hq₀_proj : IsStarProjection q₀ :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix (compactTopLeft π') hp
  set W0 := halmosBottUnitary π p hp
  set W0_mat := halmosBottMat π p hp
  have hW0_sym := mapMatrixUnitary_symHom_halmosBottUnitary π p hp
  have hW0_conj := halmosBottMat_conj_stdScalarProj π p hp
  -- Lift W0 to W̃ in M_{n+n}(Unitization ℂ (TrivialToeplitz π)).
  let Wtilde := unitalUnitizationLiftUnitary W0
  let utilde := unitalUnitizationLiftUnitary u
  have hWtilde_map : mapMatrixUnitary (n + n)
      (Unitization.starMap (TrivialToeplitz.symHom π).toNonUnitalStarAlgHom) Wtilde =
      blockDiagUnitary utilde utilde⁻¹ := by
    rw [mapMatrixUnitary_unitalUnitizationLift, hW0_sym, blockDiagUnitary_unitalUnitizationLift]
  -- Define Q_I = inr(diag(q₀, 0)) and P₁ = stdScalarProj - Q_I in M_{n+n}(K_π(R)⁺).
  let P₀I := stdScalarProj (Unitization ℂ (CompactStabAlg π')) (n + n) n
  let Q_I : Matrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ (CompactStabAlg π')) :=
    (Matrix.finBlockDiag q₀ (0 : Matrix (Fin n) (Fin n) (CompactStabAlg π'))).map
      (Unitization.inrNonUnitalStarAlgHom ℂ (CompactStabAlg π'))
  have hQ_proj : IsStarProjection Q_I :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix
      (Unitization.inrNonUnitalStarAlgHom ℂ (CompactStabAlg π'))
      (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hq₀_proj (.zero _))
  have hP0Q : P₀I * Q_I = Q_I := by
    refine Matrix.ext fun a b ↦ ?_
    rw [Matrix.mul_apply]
    have hdiag : ∀ c : Fin (n + n),
        P₀I a c = if a = c then (if a.val < n then 1 else 0) else 0 := fun c ↦
      stdScalarProj_apply' (Unitization ℂ (CompactStabAlg π')) (n + n) n a c
    simp_rw [hdiag]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]
      by_cases ha : a.val < n
      · simp [ha]
      · simp only [ha, ↓reduceIte, zero_mul]
        refine Fin.addCases (fun i hi ↦ absurd i.isLt hi) (fun i _ ↦ ?_) a ha
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b
        · dsimp only [Q_I]
          rw [Matrix.map_apply, Matrix.finBlockDiag_natAdd_castAdd, map_zero]
        · dsimp only [Q_I]
          rw [Matrix.map_apply, Matrix.finBlockDiag_natAdd_natAdd, Matrix.zero_apply, map_zero]
    · intro c _ hca; simp [Ne.symm hca]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hQ_star : Q_Iᴴ = Q_I := hQ_proj.isSelfAdjoint.star_eq
  have hP0_star : P₀Iᴴ = P₀I := (isStarProjection_stdScalarProj _ _ _).isSelfAdjoint.star_eq
  have hQP0 : Q_I * P₀I = Q_I := by
    have h := congrArg Matrix.conjTranspose hP0Q
    rw [Matrix.conjTranspose_mul, hQ_star, hP0_star] at h
    exact h
  let P₁ := P₀I - Q_I
  have hP₁_proj : IsStarProjection P₁ := by
    refine ⟨?_, ?_⟩
    · change (P₀I - Q_I) * (P₀I - Q_I) = P₀I - Q_I
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        (isStarProjection_stdScalarProj _ _ _).isIdempotentElem.eq,
        hQ_proj.isIdempotentElem.eq, hP0Q, hQP0]
      abel
    · change (P₀I - Q_I)ᴴ = P₀I - Q_I
      rw [Matrix.conjTranspose_sub, hP0_star, hQ_star]
  have hP₁Q_zero : P₁ * Q_I = 0 := by
    change (P₀I - Q_I) * Q_I = 0
    rw [Matrix.sub_mul, hP0Q, hQ_proj.isIdempotentElem.eq, sub_self]
  have hP₁_map : P₁.map (Unitization.starMap (TrivialToeplitz.incl π)) =
      CStarMatrix.ofMatrix.symm Wtilde.val *
        stdScalarProj (Unitization ℂ (TrivialToeplitz π)) (n + n) n *
        (CStarMatrix.ofMatrix.symm Wtilde.val)ᴴ := by
    let e := unitizationUnitalEquiv (TrivialToeplitz π)
    let φ₁ : Unitization ℂ (TrivialToeplitz π) →⋆ₐ[ℂ] TrivialToeplitz π :=
      (StarAlgHom.fst ℂ (TrivialToeplitz π) ℂ).comp e.toStarAlgHom
    let φ₂ : Unitization ℂ (TrivialToeplitz π) →⋆ₐ[ℂ] ℂ :=
      (StarAlgHom.snd ℂ (TrivialToeplitz π) ℂ).comp e.toStarAlgHom
    have hpair_ext : ∀ M₁ M₂ : Matrix (Fin (n + n)) (Fin (n + n))
        (Unitization ℂ (TrivialToeplitz π)),
        M₁.map φ₁ = M₂.map φ₁ → M₁.map φ₂ = M₂.map φ₂ → M₁ = M₂ :=
      fun M₁ M₂ h₁ h₂ ↦
        Matrix.ext fun a b ↦
          e.injective (Prod.ext (congrFun (congrFun h₁ a) b) (congrFun (congrFun h₂ a) b))
    have hP₁_sub : P₁.map (Unitization.starMap (TrivialToeplitz.incl π)) =
        stdScalarProj (Unitization ℂ (TrivialToeplitz π)) (n + n) n -
          Q_I.map (Unitization.starMap (TrivialToeplitz.incl π)) := by
      rw [← map_stdScalarProj (Unitization.starMap (TrivialToeplitz.incl π)) (n + n) n]
      exact Matrix.ext fun a b ↦ map_sub (Unitization.starMap (TrivialToeplitz.incl π)) _ _
    refine hpair_ext _ _ ?_ ?_
    · have hφ₁W : (CStarMatrix.ofMatrix.symm Wtilde.val).map φ₁ = W0_mat := by
        refine Matrix.ext fun a b ↦ ?_
        change (e ((unitalUnitizationLiftUnitary W0).val a b)).1 = W0_mat a b
        rw [unitalUnitizationLiftUnitary_apply]
        simp only [e, unitizationUnitalEquiv_apply, Unitization.snd_add, Unitization.snd_inl,
          zero_add, Unitization.snd_inr, Unitization.fst_add, Unitization.fst_inl,
          Unitization.fst_inr, add_zero]
        have hW0_ent : W0.val a b = W0_mat a b := rfl
        rw [hW0_ent]
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab]
      have hφ₁P₁ : (P₁.map (Unitization.starMap (TrivialToeplitz.incl π))).map φ₁ =
          stdScalarProj (TrivialToeplitz π) (n + n) n -
            (Matrix.finBlockDiag q₀
              (0 : Matrix (Fin n) (Fin n) (CompactStabAlg π'))).map
              (TrivialToeplitz.incl π) := by
        rw [hP₁_sub]
        have hsub : (stdScalarProj (Unitization ℂ (TrivialToeplitz π)) (n + n) n -
            Q_I.map (Unitization.starMap (TrivialToeplitz.incl π))).map φ₁ =
            (stdScalarProj (Unitization ℂ (TrivialToeplitz π)) (n + n) n).map φ₁ -
              (Q_I.map (Unitization.starMap (TrivialToeplitz.incl π))).map φ₁ :=
          Matrix.ext fun a b ↦ map_sub φ₁ _ _
        rw [hsub, map_stdScalarProj φ₁ (n + n) n]
        congr 1
        refine Matrix.ext fun a b ↦ ?_
        rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply]
        change (e (Unitization.starMap (TrivialToeplitz.incl π)
            (Unitization.inr (Matrix.finBlockDiag q₀ 0 a b)))).1 = _
        rw [Unitization.starMap_inr]
        simp [e, unitizationUnitalEquiv_apply]
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.conjTranspose_map φ₁ (map_star _), hφ₁W,
        map_stdScalarProj φ₁ (n + n) n, hφ₁P₁, hW0_conj]
    · have hφ₂W : (CStarMatrix.ofMatrix.symm Wtilde.val).map φ₂ = 1 := by
        refine Matrix.ext fun a b ↦ ?_
        change (e ((unitalUnitizationLiftUnitary W0).val a b)).2 =
          (1 : Matrix (Fin (n + n)) (Fin (n + n)) ℂ) a b
        rw [unitalUnitizationLiftUnitary_apply, Matrix.one_apply]
        simp only [e, unitizationUnitalEquiv_apply, Unitization.fst_add, Unitization.fst_inl,
          Unitization.fst_inr, add_zero]
      have hφ₂P₁ : (P₁.map (Unitization.starMap (TrivialToeplitz.incl π))).map φ₂ =
          stdScalarProj ℂ (n + n) n := by
        rw [hP₁_sub]
        have hsub : (stdScalarProj (Unitization ℂ (TrivialToeplitz π)) (n + n) n -
            Q_I.map (Unitization.starMap (TrivialToeplitz.incl π))).map φ₂ =
            (stdScalarProj (Unitization ℂ (TrivialToeplitz π)) (n + n) n).map φ₂ -
              (Q_I.map (Unitization.starMap (TrivialToeplitz.incl π))).map φ₂ :=
          Matrix.ext fun a b ↦ map_sub φ₂ _ _
        rw [hsub, map_stdScalarProj φ₂ (n + n) n]
        have hQ0 : (Q_I.map (Unitization.starMap (TrivialToeplitz.incl π))).map φ₂ = 0 := by
          refine Matrix.ext fun a b ↦ ?_
          rw [Matrix.map_apply, Matrix.map_apply]
          change (e (Unitization.starMap (TrivialToeplitz.incl π)
              (Unitization.inr (Matrix.finBlockDiag q₀ 0 a b)))).2 = 0
          rw [Unitization.starMap_inr]
          simp [e, unitizationUnitalEquiv_apply]
        rw [hQ0, sub_zero]
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.conjTranspose_map φ₂ (map_star _), hφ₂W,
        Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
        map_stdScalarProj φ₂ (n + n) n, hφ₂P₁]
  -- Conclude via indexOfUnitary_eq_of_lift + indexOfLift_eq_of_proj + orthogonal projection sum!
  change indexHom (TrivialToeplitz.incl_injective π) (TrivialToeplitz.symHom_surjective π)
      (TrivialToeplitz.exact π)
      ((NK1.unitalEquiv (UnitalLoop R)).symm (unitalBottLoop R (StarProjection.k0OfProj p hp))) =
    -NK0.map (compactTopLeft π') ((NK0.unitalEquiv R).symm (StarProjection.k0OfProj p hp))
  rw [unitalBottLoop_k0OfProj, ← k1OfUnitary_unitalUnitizationLiftUnitary,
    indexHom_k1OfUnitary, indexOfUnitary_eq_of_lift _ _ _ Wtilde hWtilde_map]
  refine Subtype.ext ?_
  rw [indexOfLift_eq_of_proj _ _ Wtilde hWtilde_map P₁ hP₁_proj hP₁_map]
  have horth : StarProjection.k0OfProj P₁ hP₁_proj + StarProjection.k0OfProj Q_I hQ_proj =
      StarProjection.k0OfProj P₀I (isStarProjection_stdScalarProj _ _ _) := by
    rw [← StarProjection.k0OfProj_add_of_mul_eq_zero hP₁_proj hQ_proj hP₁Q_zero]
    exact k0OfProj_eq_of_eq _ (isStarProjection_stdScalarProj _ _ _) (sub_add_cancel P₀I Q_I)
  have hdiff : StarProjection.k0OfProj P₁ hP₁_proj -
      StarProjection.k0OfProj P₀I (isStarProjection_stdScalarProj _ _ _) =
      -StarProjection.k0OfProj Q_I hQ_proj := by
    rw [← horth]; abel
  rw [hdiff]
  change -StarProjection.k0OfProj Q_I hQ_proj =
    -(StarProjection.OrderedK0.map (Unitization.starMap (compactTopLeft π'))
      ((NK0.unitalEquiv R).symm (StarProjection.k0OfProj p hp)).val)
  congr 1
  rw [NK0.coe_unitalEquiv_symm, StarProjection.OrderedK0.map_k0OfProj,
    StarProjection.OrderedK0.map_k0OfProj]
  have hQ_eq : Q_I =
      Matrix.finBlockDiag (p.map (Unitization.inrNonUnitalStarAlgHom ℂ R) |>.map
          (Unitization.starMap (compactTopLeft π'))) 0 := by
    refine Matrix.ext fun a b ↦ ?_
    refine Fin.addCases (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b)
      (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b) a
    · dsimp only [Q_I, q₀]
      rw [Matrix.map_apply, Matrix.finBlockDiag_castAdd_castAdd,
        Matrix.finBlockDiag_castAdd_castAdd, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply]
      exact (Unitization.starMap_inr (compactTopLeft π') (p i j)).symm
    · dsimp only [Q_I]
      rw [Matrix.map_apply, Matrix.finBlockDiag_castAdd_natAdd,
        Matrix.finBlockDiag_castAdd_natAdd, map_zero]
    · dsimp only [Q_I]
      rw [Matrix.map_apply, Matrix.finBlockDiag_natAdd_castAdd,
        Matrix.finBlockDiag_natAdd_castAdd, map_zero]
    · dsimp only [Q_I]
      rw [Matrix.map_apply, Matrix.finBlockDiag_natAdd_natAdd,
        Matrix.finBlockDiag_natAdd_natAdd, Matrix.zero_apply, Matrix.zero_apply, map_zero]
  have hp_inr : IsStarProjection ((p.map (Unitization.inrNonUnitalStarAlgHom ℂ R)).map
      (Unitization.starMap (compactTopLeft π'))) :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix
      (Unitization.starMap (compactTopLeft π'))
      (StarProjection.MatrixProjection.isStarProjection_map_matrix
        (Unitization.inrNonUnitalStarAlgHom ℂ R) hp)
  rw [k0OfProj_eq_of_eq hQ_proj
      (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hp_inr (.zero _)) hQ_eq,
    k0OfProj_finBlockDiag_zero_right]

end HalmosIndex

/-! ### Section 3: Unital Bott Periodicity -/

section UnitalBottPeriodicity

private theorem unitalBottLoop_injective_of_faithful {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : R →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : Function.Injective (toNonUnitalRep π)) :
    Function.Injective (unitalBottLoop R) := by
  intro x y hxy
  have h1 := indexHom_trivialToeplitz_unitalBottLoop π x
  have h2 := indexHom_trivialToeplitz_unitalBottLoop π y
  rw [hxy] at h1
  have hneg : -NK0.map (compactTopLeft (toNonUnitalRep π)) ((NK0.unitalEquiv R).symm x) =
      -NK0.map (compactTopLeft (toNonUnitalRep π)) ((NK0.unitalEquiv R).symm y) :=
    h1.symm.trans h2
  exact (NK0.unitalEquiv R).symm.injective ((nk0_compactTopLeft_bijective hπ).1 (neg_inj.mp hneg))

/-- **Injectivity of `unitalBottLoop`**: proved by applying the Halmos lift formula to the
faithful universal Gelfand–Naimark representation and using compact stabilization. -/
theorem unitalBottLoop_injective (R : Type*) [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] :
    Function.Injective (unitalBottLoop R) :=
  unitalBottLoop_injective_of_faithful (unitalGelfandNaimarkRep R)
    (fun _ _ h ↦ injective_unitalGelfandNaimarkRep R h)

/-- Evaluation at $0$ on `LoopCStar R` annihilates the image of `unitalBottLoop R` in
`NK1 (LoopCStar R)`. -/
lemma nk1_map_toLoopCStar_comp_evalZero (R : Type*)
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (x : StarProjection.OrderedK0 R) :
    NK1.map (LoopCStar.evalZero R)
      (NK1.map (UnitalLoop.toLoopCStar R)
        ((NK1.unitalEquiv (UnitalLoop R)).symm (unitalBottLoop R x))) = 0 := by
  apply (NK1.unitalEquiv R).injective
  rw [map_zero, ← AddMonoidHom.comp_apply, ← NK1.map_comp]
  have hcomp : (LoopCStar.evalZero R).comp (UnitalLoop.toLoopCStar R) =
      (UnitalLoop.evalZero R).toNonUnitalStarAlgHom :=
    NonUnitalStarAlgHom.ext fun _ ↦ rfl
  rw [hcomp, NK1.unitalEquiv_map, (NK1.unitalEquiv (UnitalLoop R)).apply_symm_apply]
  exact congrArg (fun f : StarProjection.OrderedK0 R →+ K1Group R ↦ f x)
    (map_evalZero_comp_unitalBottLoop R)

/-- **Unital Bott periodicity isomorphism** $K_0(R) \simeq_+ NK_1(SR)$ for any unital
$C^*$-algebra $R$. -/
noncomputable def unitalBottEquiv (R : Type*) [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] :
    StarProjection.OrderedK0 R ≃+ NK1 (Suspension R) := by
  let ψ : StarProjection.OrderedK0 R →+ NK1 (LoopCStar R) :=
    (NK1.map (UnitalLoop.toLoopCStar R)).comp
      ((NK1.unitalEquiv (UnitalLoop R)).symm.toAddMonoidHom.comp (unitalBottLoop R))
  have ⟨hinj_of, _, hex⟩ := LoopCStar.nk1_split_exact R
  have hex_ψ : ∀ x : StarProjection.OrderedK0 R,
      ∃ z : NK1 (Suspension R), NK1.map (LoopCStar.ofSuspension R) z = ψ x := fun x ↦
    (hex (ψ x)).mp (nk1_map_toLoopCStar_comp_evalZero R x)
  let β : StarProjection.OrderedK0 R →+ NK1 (Suspension R) :=
    { toFun := fun x ↦ (hex_ψ x).choose
      map_zero' := hinj_of (by rw [(hex_ψ 0).choose_spec, map_zero, map_zero])
      map_add' := fun x y ↦ hinj_of (by
        rw [(hex_ψ (x + y)).choose_spec, map_add, map_add, (hex_ψ x).choose_spec,
          (hex_ψ y).choose_spec]) }
  have hβ_spec : ∀ x : StarProjection.OrderedK0 R,
      NK1.map (LoopCStar.ofSuspension R) (β x) = ψ x := fun x ↦ (hex_ψ x).choose_spec
  have hto_inj : Function.Injective (NK1.map (UnitalLoop.toLoopCStar R)) := fun a b hab ↦ by
    have h := congrArg (NK1.map (UnitalLoop.ofLoopCStar R)) hab
    rw [← AddMonoidHom.comp_apply, ← NK1.map_comp, ← AddMonoidHom.comp_apply,
      ← NK1.map_comp, UnitalLoop.ofLoopCStar_comp_toLoopCStar, NK1.map_id] at h
    exact h
  refine AddEquiv.ofBijective β ⟨?_, ?_⟩
  · intro x y hxy
    have h := congrArg (NK1.map (LoopCStar.ofSuspension R)) hxy
    rw [hβ_spec, hβ_spec] at h
    exact unitalBottLoop_injective R ((NK1.unitalEquiv (UnitalLoop R)).symm.injective (hto_inj h))
  · intro z
    let w : NK1 (LoopCStar R) := NK1.map (LoopCStar.ofSuspension R) z
    let y : K1Group (UnitalLoop R) :=
      NK1.unitalEquiv (UnitalLoop R) (NK1.map (UnitalLoop.ofLoopCStar R) w)
    have hy0 : K1Group.map (UnitalLoop.evalZero R) y = 0 := by
      dsimp only [y]
      rw [← NK1.unitalEquiv_map, ← AddMonoidHom.comp_apply, ← NK1.map_comp]
      have hcomp : (UnitalLoop.evalZero R).toNonUnitalStarAlgHom.comp (UnitalLoop.ofLoopCStar R) =
          LoopCStar.evalZero R := NonUnitalStarAlgHom.ext fun _ ↦ rfl
      rw [hcomp, (hex w).mpr ⟨z, rfl⟩, map_zero]
    obtain ⟨x, hx⟩ := unitalBottLoop_surjective_ker_evalZero y hy0
    refine ⟨x, hinj_of ?_⟩
    rw [hβ_spec]
    change NK1.map (UnitalLoop.toLoopCStar R)
        ((NK1.unitalEquiv (UnitalLoop R)).symm (unitalBottLoop R x)) = w
    rw [hx]
    dsimp only [y]
    rw [(NK1.unitalEquiv (UnitalLoop R)).symm_apply_apply,
      ← AddMonoidHom.comp_apply, ← NK1.map_comp, UnitalLoop.toLoopCStar_comp_ofLoopCStar,
      NK1.map_id, AddMonoidHom.id_apply]

/-- Defining characterization of `unitalBottEquiv R` inside `NK1 (LoopCStar R)`. -/
theorem map_ofSuspension_unitalBottEquiv (R : Type*)
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (x : StarProjection.OrderedK0 R) :
    NK1.map (LoopCStar.ofSuspension R) (unitalBottEquiv R x) =
      NK1.map (UnitalLoop.toLoopCStar R)
        ((NK1.unitalEquiv (UnitalLoop R)).symm (unitalBottLoop R x)) :=
  Classical.choose_spec
    ((LoopCStar.nk1_split_exact R).2.2
      (NK1.map (UnitalLoop.toLoopCStar R)
        ((NK1.unitalEquiv (UnitalLoop R)).symm (unitalBottLoop R x))) |>.mp
      (nk1_map_toLoopCStar_comp_evalZero R x))

/-- **Naturality of `unitalBottEquiv`** with respect to unital $*$-homomorphisms. -/
theorem unitalBottEquiv_natural {R S : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    [CStarAlgebra S] [PartialOrder S] [StarOrderedRing S]
    (φ : R →⋆ₐ[ℂ] S) (x : StarProjection.OrderedK0 R) :
    NK1.map (Suspension.map φ.toNonUnitalStarAlgHom) (unitalBottEquiv R x) =
      unitalBottEquiv S (StarProjection.OrderedK0.map φ x) := by
  apply (LoopCStar.nk1_split_exact S).1
  rw [map_ofSuspension_unitalBottEquiv, ← AddMonoidHom.comp_apply, ← NK1.map_comp]
  have h1 : (LoopCStar.ofSuspension S).comp (Suspension.map φ.toNonUnitalStarAlgHom) =
      (LoopCStar.map φ.toNonUnitalStarAlgHom).comp (LoopCStar.ofSuspension R) :=
    NonUnitalStarAlgHom.ext fun _ ↦ LoopCStar.ext fun _ ↦ rfl
  rw [h1, NK1.map_comp, AddMonoidHom.comp_apply, map_ofSuspension_unitalBottEquiv,
    ← AddMonoidHom.comp_apply, ← NK1.map_comp]
  have h2 : (LoopCStar.map φ.toNonUnitalStarAlgHom).comp (UnitalLoop.toLoopCStar R) =
      (UnitalLoop.toLoopCStar S).comp (UnitalLoop.map φ).toNonUnitalStarAlgHom :=
    NonUnitalStarAlgHom.ext fun _ ↦ LoopCStar.ext fun _ ↦ rfl
  rw [h2, NK1.map_comp, AddMonoidHom.comp_apply]
  congr 1
  apply (NK1.unitalEquiv (UnitalLoop S)).injective
  rw [NK1.unitalEquiv_map, (NK1.unitalEquiv (UnitalLoop R)).apply_symm_apply,
    (NK1.unitalEquiv (UnitalLoop S)).apply_symm_apply]
  exact congrArg (fun f : StarProjection.OrderedK0 R →+ K1Group (UnitalLoop S) ↦ f x)
    (unitalBottLoop_natural φ)

end UnitalBottPeriodicity

end CStarAlgebra
