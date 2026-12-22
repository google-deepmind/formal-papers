module

public import PaperLib.Algebra.NonAssociative.Truss.Absorber
public import Mathlib.Data.Matrix.Basis

/-!
# Semidirect, Twisted, and Hemisemi-Direct Product Trusses

Construction and classification of associative distributive product multiplications on the Cartesian
square $T \times T$ of a truss $T$ (equipped with the coordinatewise abelian heap structure):
unbundled twisted and semidirect operations (`PaperLib.Truss.twistedMul`,
`PaperLib.Truss.semidirectMul`), central twisted product trusses `PaperLib.Truss.TwistedProd`
($T \bowtie_e T$ for central $e \in Z(T)$), absorber semidirect product trusses
`PaperLib.Truss.Semidirect` ($T \ltimes T$ for a two-sided absorber $e \in T$),
non-associativity counterexamples showing sharpness of the absorber and centrality hypotheses
(`PaperLib.Truss.semidirectMul_distrib`,
`PaperLib.Truss.not_assoc_semidirectMul_ringTruss_int_one`,
`PaperLib.Truss.not_assoc_twistedMul_matrix_int_e11`), left, right, and medium hemisemi-direct
product trusses (`PaperLib.Truss.LeftHemiProd`, `PaperLib.Truss.RightHemiProd`,
`PaperLib.Truss.MediumProd`), and equational operator-graph characterizations via subtrusses.

## Main declarations

- `PaperLib.Truss.twistedMul`, `PaperLib.Truss.semidirectMul`,
  `PaperLib.Truss.isTrussMul_twistedMul`, `PaperLib.Truss.semidirectMul_distrib`: unbundled
  twisted and absorber semidirect operations on $T \times T$, truss-multiplication criterion for
  central twists, and unconditional heap distributivity of `PaperLib.Truss.semidirectMul`.
- `PaperLib.Truss.TwistedProd`, `PaperLib.Truss.TwistedProd.equiv`,
  `PaperLib.Truss.TwistedProd.instAbelianHeap`, `PaperLib.Truss.TwistedProd.instTruss`,
  `PaperLib.Truss.TwistedProd.fst`, `PaperLib.Truss.TwistedProd.diag`,
  `PaperLib.Truss.exists_subtruss_graph_twistedProd_iff`: central twisted product truss
  $T \bowtie_e T$ and weight-$e$ Rota--Baxter graph characterization.
- `PaperLib.Truss.Semidirect`, `PaperLib.Truss.Semidirect.equiv`,
  `PaperLib.Truss.Semidirect.instAbelianHeap`, `PaperLib.Truss.Semidirect.instTruss`,
  `PaperLib.Truss.Semidirect.isAbsorber_zero`, `PaperLib.Truss.Semidirect.equivTwistedProd`,
  `PaperLib.Truss.exists_subtruss_graph_semidirect_iff`: absorber semidirect product truss
  $T \ltimes T$, its two-sided absorber $(e, e)$, isomorphism with $T \bowtie_e T$, and
  weight-$0$ Rota--Baxter graph characterization.
- `PaperLib.Truss.not_assoc_semidirectMul_ringTruss_int_one`,
  `PaperLib.Truss.not_assoc_twistedMul_matrix_int_e11`: sharpness counterexamples on
  $\mathcal{T}(\mathbb{Z})$ at $e_0 = 1$ and $\mathcal{T}(M_2(\mathbb{Z}))$ at $E_{11}$.
- `PaperLib.Truss.LeftHemiProd`, `PaperLib.Truss.RightHemiProd`, `PaperLib.Truss.MediumProd`,
  `PaperLib.Truss.MediumProd.trussEquivProd`, `PaperLib.Truss.MediumProd.snd`,
  `PaperLib.Truss.not_isTrussHom_snd_leftHemiProd_int`,
  `PaperLib.Truss.not_isTrussHom_snd_rightHemiProd_int`,
  `PaperLib.Truss.exists_subtruss_graph_leftHemiProd_iff`,
  `PaperLib.Truss.exists_subtruss_graph_rightHemiProd_iff`,
  `PaperLib.Truss.exists_subtruss_graph_mediumProd_iff`: left, right, and medium hemisemi-direct
  product trusses, projection/diagonal homomorphisms, absorber preservation, and operator-graph
  characterizations.

## References

* T. Chtioui, M. Elhamdadi, S. Mabrouk, A. Makhlouf, *Rota-Baxter type operators on trusses and
  derived structures*, arXiv:2504.19293 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open scoped AbelianHeap

namespace Truss

section UnbundledProducts
variable {T : Type*} [Truss T]

/-- Twisted product multiplication
$(a, x) \boxdot_e (b, y) := (ab, \llbracket ay, exy, xb \rrbracket)$ on the Cartesian square
$T \times T$ of a truss $T$ with twist parameter $e \in T$. -/
@[expose] def twistedMul (e : T) (p q : T × T) : T × T :=
  (p.1 * q.1, ⦃p.1 * q.2, e * p.2 * q.2, p.2 * q.1⦄)

/-- Definitional unfolding for `Truss.twistedMul`. -/
theorem twistedMul_def (e : T) (p q : T × T) :
    twistedMul e p q = (p.1 * q.1, ⦃p.1 * q.2, e * p.2 * q.2, p.2 * q.1⦄) := rfl

@[simp, grind =] theorem twistedMul_fst (e : T) (p q : T × T) :
    (twistedMul e p q).1 = p.1 * q.1 := rfl

@[simp, grind =] theorem twistedMul_snd (e : T) (p q : T × T) :
    (twistedMul e p q).2 = ⦃p.1 * q.2, e * p.2 * q.2, p.2 * q.1⦄ := rfl

@[simp, grind =] theorem twistedMul_mk (e a x b y : T) :
    twistedMul e (a, x) (b, y) = (a * b, ⦃a * y, e * x * y, x * b⦄) := rfl

/-- Absorber semidirect product multiplication $(a, x) \odot_e (b, y) :=
(ab, \llbracket ay, e, xb \rrbracket)$ on the Cartesian square $T \times T$ of a truss $T$ with
parameter $e \in T$. -/
@[expose] def semidirectMul (e : T) (p q : T × T) : T × T :=
  (p.1 * q.1, ⦃p.1 * q.2, e, p.2 * q.1⦄)

/-- Definitional unfolding for `Truss.semidirectMul`. -/
theorem semidirectMul_def (e : T) (p q : T × T) :
    semidirectMul e p q = (p.1 * q.1, ⦃p.1 * q.2, e, p.2 * q.1⦄) := rfl

@[simp, grind =] theorem semidirectMul_fst (e : T) (p q : T × T) :
    (semidirectMul e p q).1 = p.1 * q.1 := rfl

@[simp, grind =] theorem semidirectMul_snd (e : T) (p q : T × T) :
    (semidirectMul e p q).2 = ⦃p.1 * q.2, e, p.2 * q.1⦄ := rfl

@[simp, grind =] theorem semidirectMul_mk (e a x b y : T) :
    semidirectMul e (a, x) (b, y) = (a * b, ⦃a * y, e, x * b⦄) := rfl

/-- Any two-sided absorber $e \in T$ is central in $T$. -/
theorem IsAbsorber.mul_comm {e : T} (he : IsAbsorber e) (x : T) : e * x = x * e :=
  (he.1 x).trans (he.2 x).symm

/-- When $e \in T$ is a two-sided absorber, `Truss.twistedMul` $e$ coincides with
`Truss.semidirectMul` $e$. -/
theorem twistedMul_eq_semidirectMul {e : T} (he : IsAbsorber e) (p q : T × T) :
    twistedMul e p q = semidirectMul e p q :=
  Prod.ext rfl (by simp only [twistedMul_snd, semidirectMul_snd, he.1])

private theorem heap_twisted_assoc {H : Type*} [AbelianHeap H] (u₁ u₂ u₃ u₄ u₅ u₆ u₇ : H) :
    ⦃u₁, ⦃u₂, u₃, u₄⦄, ⦃u₅, u₆, u₇⦄⦄ = ⦃⦃u₁, u₂, u₅⦄, ⦃u₄, u₃, u₆⦄, u₇⦄ := by
  calc ⦃u₁, ⦃u₂, u₃, u₄⦄, ⦃u₅, u₆, u₇⦄⦄
      = ⦃⦃u₁, u₂, u₃⦄, u₄, ⦃u₅, u₆, u₇⦄⦄ := AbelianHeap.bracket_middle _ _ _ _ _
    _ = ⦃u₁, u₂, ⦃u₃, u₄, ⦃u₅, u₆, u₇⦄⦄⦄ := AbelianHeap.bracket_assoc _ _ _ _ _
    _ = ⦃u₁, u₂, ⦃⦃u₃, u₄, u₅⦄, u₆, u₇⦄⦄ := by rw [← AbelianHeap.bracket_assoc u₃ u₄ u₅ u₆ u₇]
    _ = ⦃u₁, u₂, ⦃⦃u₅, u₄, u₃⦄, u₆, u₇⦄⦄ := by rw [AbelianHeap.bracket_comm u₃ u₄ u₅]
    _ = ⦃u₁, u₂, ⦃u₅, u₄, ⦃u₃, u₆, u₇⦄⦄⦄ := by rw [AbelianHeap.bracket_assoc u₅ u₄ u₃ u₆ u₇]
    _ = ⦃⦃u₁, u₂, u₅⦄, u₄, ⦃u₃, u₆, u₇⦄⦄ := by rw [← AbelianHeap.bracket_assoc]
    _ = ⦃⦃⦃u₁, u₂, u₅⦄, u₄, u₃⦄, u₆, u₇⦄ := by rw [← AbelianHeap.bracket_assoc]
    _ = ⦃⦃u₁, u₂, u₅⦄, ⦃u₄, u₃, u₆⦄, u₇⦄ := (AbelianHeap.bracket_middle _ _ _ _ _).symm

/-- For any central element $e \in Z(T)$, `Truss.twistedMul` $e$ is a truss multiplication on
$T \times T$. -/
theorem isTrussMul_twistedMul {e : T} (he : ∀ x : T, e * x = x * e) :
    IsTrussMul (twistedMul e) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩
    apply Prod.ext
    · exact mul_assoc a b c
    · simp only [twistedMul_mk, mul_bracket, bracket_mul, mul_assoc]
      have ha : e * (a * (y * z)) = a * (e * (y * z)) := by rw [← mul_assoc, he a, mul_assoc]
      have hx : e * (e * (x * (y * z))) = e * (x * (e * (y * z))) := by
        rw [← mul_assoc e x (y * z), he x, mul_assoc x e (y * z)]
      rw [← ha, ← hx]
      simpa only [mul_assoc] using
        heap_twisted_assoc (a * (b * z)) (e * (a * (y * z))) (e * (e * (x * (y * z))))
          (e * (x * (b * z))) (a * (y * c)) (e * (x * (y * c))) (x * (b * c))
  · rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ⟨d, t⟩
    apply Prod.ext
    · exact mul_bracket a b c d
    · simp only [Prod.mk_bracket_mk, twistedMul_mk, mul_bracket, AbelianHeap.interchange]
  · rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ⟨d, t⟩
    apply Prod.ext
    · exact bracket_mul a b c d
    · simp only [Prod.mk_bracket_mk, twistedMul_mk, mul_bracket, bracket_mul,
        AbelianHeap.interchange]

/-- For any two-sided absorber $e \in T$, `Truss.semidirectMul` $e$ is a truss multiplication on
$T \times T$. -/
theorem isTrussMul_semidirectMul {e : T} (he : IsAbsorber e) : IsTrussMul (semidirectMul e) := by
  have htw := isTrussMul_twistedMul he.mul_comm
  simpa only [isTrussMul_iff, twistedMul_eq_semidirectMul he] using htw

/-- For an arbitrary parameter $e_0 \in T$ (without assuming $e_0$ is an absorber),
`Truss.semidirectMul` $e_0$ distributes on both sides over the product abelian heap bracket on
$T \times T$. -/
theorem semidirectMul_distrib (e₀ : T) :
    (∀ p q r s : T × T,
      semidirectMul e₀ p ⦃q, r, s⦄ =
        ⦃semidirectMul e₀ p q, semidirectMul e₀ p r, semidirectMul e₀ p s⦄) ∧
    (∀ p q r s : T × T,
      semidirectMul e₀ ⦃p, q, r⦄ s =
        ⦃semidirectMul e₀ p s, semidirectMul e₀ q s, semidirectMul e₀ r s⦄) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ⟨d, t⟩
    apply Prod.ext
    · exact mul_bracket a b c d
    · simp only [Prod.mk_bracket_mk, semidirectMul_mk, mul_bracket]
      conv_lhs => rw [← AbelianHeap.bracket_self e₀]
      exact AbelianHeap.interchange _ _ _ _ _ _ _ _ _
  · rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ⟨d, t⟩
    apply Prod.ext
    · exact bracket_mul a b c d
    · simp only [Prod.mk_bracket_mk, semidirectMul_mk, bracket_mul]
      conv_lhs => rw [← AbelianHeap.bracket_self e₀]
      exact AbelianHeap.interchange _ _ _ _ _ _ _ _ _

end UnbundledProducts

section GraphHelper

private theorem exists_subtruss_graph_iff_aux {T W : Type*} [Truss T] [Truss W]
    (toProd : W → T × T) (of : T × T → W)
    (hl : ∀ p : W, of (toProd p) = p) (hr : ∀ p : T × T, toProd (of p) = p)
    (hbr : ∀ a b c : W, toProd ⦃a, b, c⦄ = ⦃toProd a, toProd b, toProd c⦄)
    (op : T → T → T → T → T)
    (hmul : ∀ a x b y : T, toProd (of (a, x) * of (b, y)) = (a * b, op a x b y))
    (f : T → T) :
    (∃ S : Subtruss W, (S : Set W) = {p : W | (toProd p).1 = f (toProd p).2}) ↔
      IsHeapHom f ∧ ∀ x y : T, f x * f y = f (op (f x) x (f y) y) := by
  constructor
  · rintro ⟨S, hS⟩
    have hmem : ∀ x : T, of (f x, x) ∈ S := fun x ↦ by
      change of (f x, x) ∈ (S : Set W)
      rw [hS, Set.mem_ofPred_eq, hr]
    refine ⟨fun a b c ↦ ?_, fun x y ↦ ?_⟩
    · have hbr_mem : ⦃of (f a, a), of (f b, b), of (f c, c)⦄ ∈ (S : Set W) :=
        S.heapOp_mem (hmem a) (hmem b) (hmem c)
      rw [hS, Set.mem_ofPred_eq, hbr, hr, hr, hr] at hbr_mem
      exact hbr_mem.symm
    · have hmul_mem : of (f x, x) * of (f y, y) ∈ (S : Set W) := S.mul_mem (hmem x) (hmem y)
      rw [hS, Set.mem_ofPred_eq, hmul] at hmul_mem
      exact hmul_mem
  · rintro ⟨hf, hmul_f⟩
    refine ⟨{
      carrier := {p : W | (toProd p).1 = f (toProd p).2}
      heapOp_mem' := fun {a b c} ha hb hc ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb hc ⊢
        rw [hbr, Prod.fst_bracket, Prod.snd_bracket, hf, ha, hb, hc]
      mul_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        have ha_eq : a = of ((toProd a).1, (toProd a).2) := (hl a).symm
        have hb_eq : b = of ((toProd b).1, (toProd b).2) := (hl b).symm
        conv_lhs => rw [ha_eq, hb_eq, hmul]
        conv_rhs => rw [ha_eq, hb_eq, hmul]
        dsimp
        rw [ha, hb]
        exact hmul_f (toProd a).2 (toProd b).2
    }, rfl⟩

end GraphHelper

section TwistedProduct

/-- The **central twisted product truss** $T \bowtie_e T$ associated to a truss $T$ and a central
element $e \in Z(T)$, with coordinatewise abelian heap bracket and multiplication
$(a, x) \boxdot_e (b, y) = (ab, \llbracket ay, exy, xb \rrbracket)$. -/
@[ext] structure TwistedProd (T : Type*) [Truss T] (e : T) (he : ∀ x : T, e * x = x * e) where
  /-- Wrap a pair in $T \times T$ into `TwistedProd` $T$ $e$ `he`. -/
  of ::
  /-- Extract the underlying pair in $T \times T$ from `TwistedProd` $T$ $e$ `he`. -/
  toProd : T × T

namespace TwistedProd
/-- Canonical bijection between `TwistedProd` $T$ $e$ `he` and $T \times T$. -/
@[expose] def equiv (T : Type*) [Truss T] (e : T) (he : ∀ x : T, e * x = x * e) :
    TwistedProd T e he ≃ T × T := ⟨toProd, of, fun _ ↦ rfl, fun _ ↦ rfl⟩
variable {T : Type*} [Truss T] {e : T} {he : ∀ x : T, e * x = x * e}
@[simp, grind =] theorem equiv_apply (p : TwistedProd T e he) :
    equiv T e he p = p.toProd := rfl

@[simp, grind =] theorem equiv_symm_apply (p : T × T) :
    (equiv T e he).symm p = of p := rfl

/-- Every `TwistedProd` $T$ $e$ `he` is inhabited by `of` $(e, e)$. -/
instance instInhabited : Inhabited (TwistedProd T e he) := ⟨of (e, e)⟩

/-- `TwistedProd` $T$ $e$ `he` is a subsingleton whenever $T$ is a subsingleton. -/
@[expose] instance instSubsingleton [Subsingleton T] : Subsingleton (TwistedProd T e he) :=
  (equiv T e he).injective.subsingleton

/-- `TwistedProd` $T$ $e$ `he` is nontrivial whenever $T$ is nontrivial. -/
@[expose] instance instNontrivial [Nontrivial T] : Nontrivial (TwistedProd T e he) :=
  (equiv T e he).symm.injective.nontrivial

/-- `TwistedProd` $T$ $e$ `he` carries a `Fintype` instance whenever $T$ does. -/
instance instFintype [Fintype T] : Fintype (TwistedProd T e he) :=
  Fintype.ofEquiv (T × T) (equiv T e he).symm

/-- `TwistedProd` $T$ $e$ `he` is finite whenever $T$ is finite. -/
@[expose] instance instFinite [Finite T] : Finite (TwistedProd T e he) :=
  Finite.of_equiv (T × T) (equiv T e he).symm

/-- `TwistedProd` $T$ $e$ `he` has decidable equality whenever $T$ does. -/
instance instDecidableEq [DecidableEq T] : DecidableEq (TwistedProd T e he) :=
  (equiv T e he).decidableEq

/-- Coordinatewise abelian heap structure on `TwistedProd` $T$ $e$ `he`. -/
instance instAbelianHeap : AbelianHeap (TwistedProd T e he) where
  heapOp a b c := of ⦃a.toProd, b.toProd, c.toProd⦄
  heapOp_assoc a b c x y :=
    TwistedProd.ext (AbelianHeap.heapOp_assoc a.toProd b.toProd c.toProd x.toProd y.toProd)
  heapOp_self_left a b := TwistedProd.ext (AbelianHeap.heapOp_self_left a.toProd b.toProd)
  heapOp_self_right a b := TwistedProd.ext (AbelianHeap.heapOp_self_right a.toProd b.toProd)
  heapOp_comm a b c := TwistedProd.ext (AbelianHeap.heapOp_comm a.toProd b.toProd c.toProd)

@[simp, grind =] theorem toProd_bracket (a b c : TwistedProd T e he) :
    (⦃a, b, c⦄).toProd = ⦃a.toProd, b.toProd, c.toProd⦄ := rfl

@[simp, grind =] theorem of_bracket (a b c : T × T) :
    ⦃of (e := e) (he := he) a, of b, of c⦄ = of ⦃a, b, c⦄ := rfl

/-- Canonical truss structure on `TwistedProd` $T$ $e$ `he` with multiplication
`Truss.twistedMul` $e$. -/
instance instTruss : Truss (TwistedProd T e he) where
  toAbelianHeap := instAbelianHeap
  mul p q := of (twistedMul e p.toProd q.toProd)
  mul_assoc a b c :=
    TwistedProd.ext ((isTrussMul_twistedMul he).mul_assoc a.toProd b.toProd c.toProd)
  mul_heapOp a b c d :=
    TwistedProd.ext ((isTrussMul_twistedMul he).mul_bracket a.toProd b.toProd c.toProd d.toProd)
  heapOp_mul a b c d :=
    TwistedProd.ext ((isTrussMul_twistedMul he).bracket_mul a.toProd b.toProd c.toProd d.toProd)

@[simp, grind =] theorem toProd_mul (p q : TwistedProd T e he) :
    (p * q).toProd = twistedMul e p.toProd q.toProd := rfl

@[simp, grind =] theorem mk_mul_mk (a x b y : T) :
    of (e := e) (he := he) (a, x) * of (b, y) = of (a * b, ⦃a * y, e * x * y, x * b⦄) := rfl

/-- First coordinate projection `TwistedProd` $T$ $e$ `he` $\to T$ as a `TrussHom`. -/
@[expose] def fst : TrussHom (TwistedProd T e he) T where
  toFun p := p.toProd.1; map_heapOp' _ _ _ := rfl; map_mul' _ _ := rfl

@[simp, grind =] theorem fst_apply (p : TwistedProd T e he) :
    (fst : TrussHom (TwistedProd T e he) T) p = p.toProd.1 := rfl

/-- Diagonal embedding $a \mapsto (a, a)$ as a `HeapHom` $T \to \mathrm{TwistedProd}\;T\;e$. -/
@[expose] def diagHeapHom : HeapHom T (TwistedProd T e he) where
  toFun a := of (a, a); map_bracket' _ _ _ := rfl

@[simp, grind =] theorem diagHeapHom_apply (a : T) :
    (diagHeapHom : HeapHom T (TwistedProd T e he)) a = of (a, a) := rfl

/-- Characterization of when the diagonal map $a \mapsto (a, a)$ into `TwistedProd` $T$ $e$ `he`
is a truss homomorphism: if and only if $e \cdot a \cdot b = a \cdot b$ for all $a, b \in T$ (in
particular, whenever $e$ is a multiplicative left identity). -/
theorem isTrussHom_diag_iff :
    IsTrussHom (fun a : T ↦ of (e := e) (he := he) (a, a)) ↔
      ∀ a b : T, e * a * b = a * b := by
  refine ⟨fun h a b ↦ ?_, fun hdiag ↦ ⟨fun _ _ _ ↦ rfl, fun a b ↦ ?_⟩⟩
  · have hm := congrArg (fun p : TwistedProd T e he ↦ p.toProd.2) (h.map_mul a b)
    simp only [toProd_mul, twistedMul_snd] at hm
    have hbr : ⦃a * b, a * b, a * b⦄ = ⦃a * b, e * a * b, a * b⦄ :=
      (AbelianHeap.bracket_self (a * b)).trans hm
    exact (AbelianHeap.bracket_mid_cancel hbr).symm
  · refine TwistedProd.ext (Prod.ext rfl ?_)
    simp only [toProd_mul, twistedMul_snd]
    rw [hdiag a b, AbelianHeap.malcev_right]

/-- Diagonal embedding $a \mapsto (a, a)$ as a `TrussHom` $T \to \mathrm{TwistedProd}\;T\;e$
under the exact diagonal compatibility hypothesis $e \cdot a \cdot b = a \cdot b$ (satisfied, for
instance, when $e$ is a multiplicative unit). -/
@[expose] def diag (hdiag : ∀ a b : T, e * a * b = a * b) : TrussHom T (TwistedProd T e he) where
  toFun := diagHeapHom; map_heapOp' := diagHeapHom.map_bracket'
  map_mul' a b := (isTrussHom_diag_iff.2 hdiag).map_mul a b

@[simp, grind =] theorem diag_apply (hdiag : ∀ a b : T, e * a * b = a * b) (a : T) :
    (diag hdiag : TrussHom T (TwistedProd T e he)) a = of (a, a) := rfl

@[simp] theorem fst_comp_diag (hdiag : ∀ a b : T, e * a * b = a * b) :
    (fst : TrussHom (TwistedProd T e he) T).comp (diag hdiag) = TrussHom.id T :=
  DFunLike.ext _ _ fun _ ↦ rfl
end TwistedProd

/-- Graph-subtruss classification for `TwistedProd`: the graph $\{(f(x), x) \mid x \in T\}$ is the
carrier of a subtruss of `TwistedProd` $T$ $e$ `he` if and only if $f$ is a heap homomorphism
satisfying the weight-$e$ Rota--Baxter identity
$f(x) f(y) = f(\llbracket f(x) y, e x y, x f(y) \rrbracket)$. -/
theorem exists_subtruss_graph_twistedProd_iff {T : Type*} [Truss T] (e : T)
    (he : ∀ x : T, e * x = x * e) (f : T → T) :
    (∃ S : Subtruss (TwistedProd T e he),
        (S : Set (TwistedProd T e he)) = {p | p.toProd.1 = f p.toProd.2}) ↔
      IsHeapHom f ∧ ∀ x y : T, f x * f y = f ⦃f x * y, e * x * y, x * f y⦄ :=
  exists_subtruss_graph_iff_aux TwistedProd.toProd TwistedProd.of (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun a x b y ↦ ⦃a * y, e * x * y, x * b⦄) (fun _ _ _ _ ↦ rfl) f

/-- Sharpness witness for `Truss.TwistedProd.diag`: on `RingTruss` $\mathbb{Z}$ with $e = 0$,
the diagonal map $a \mapsto (a, a)$ is not a truss homomorphism into `TwistedProd`. -/
theorem not_isTrussHom_diag_twistedProd_int_zero :
    ¬ IsTrussHom (fun a : RingTruss ℤ ↦
      TwistedProd.of (e := RingTruss.ofRing (0 : ℤ))
        (he := (RingTruss.isAbsorber_zero ℤ).mul_comm) (a, a)) := by
  rw [TwistedProd.isTrussHom_diag_iff]
  intro h
  have hv := congrArg RingTruss.val (h (RingTruss.ofRing 1) (RingTruss.ofRing 1))
  simp only [RingTruss.val_mul] at hv
  revert hv
  decide

end TwistedProduct

section SemidirectProduct

/-- The **absorber semidirect product truss** $T \ltimes T$ associated to a truss $T$ and a
two-sided absorber $e \in T$, with coordinatewise abelian heap bracket and multiplication
$(a, x) \odot (b, y) = (ab, \llbracket ay, e, xb \rrbracket)$. -/
@[ext] structure Semidirect (T : Type*) [Truss T] (e : T) (he : IsAbsorber e) where
  /-- Wrap a pair in $T \times T$ into `Semidirect` $T$ $e$ `he`. -/
  of ::
  /-- Extract the underlying pair in $T \times T$ from `Semidirect` $T$ $e$ `he`. -/
  toProd : T × T

namespace Semidirect
/-- Canonical bijection between `Semidirect` $T$ $e$ `he` and $T \times T$. -/
@[expose] def equiv (T : Type*) [Truss T] (e : T) (he : IsAbsorber e) :
    Semidirect T e he ≃ T × T := ⟨toProd, of, fun _ ↦ rfl, fun _ ↦ rfl⟩
variable {T : Type*} [Truss T] {e : T} {he : IsAbsorber e}
@[simp, grind =] theorem equiv_apply (p : Semidirect T e he) :
    equiv T e he p = p.toProd := rfl

@[simp, grind =] theorem equiv_symm_apply (p : T × T) :
    (equiv T e he).symm p = of p := rfl

/-- Every `Semidirect` $T$ $e$ `he` is inhabited by `of` $(e, e)$. -/
instance instInhabited : Inhabited (Semidirect T e he) := ⟨of (e, e)⟩

/-- `Semidirect` $T$ $e$ `he` is a subsingleton whenever $T$ is a subsingleton. -/
@[expose] instance instSubsingleton [Subsingleton T] : Subsingleton (Semidirect T e he) :=
  (equiv T e he).injective.subsingleton

/-- `Semidirect` $T$ $e$ `he` is nontrivial whenever $T$ is nontrivial. -/
@[expose] instance instNontrivial [Nontrivial T] : Nontrivial (Semidirect T e he) :=
  (equiv T e he).symm.injective.nontrivial

/-- `Semidirect` $T$ $e$ `he` carries a `Fintype` instance whenever $T$ does. -/
instance instFintype [Fintype T] : Fintype (Semidirect T e he) :=
  Fintype.ofEquiv (T × T) (equiv T e he).symm

/-- `Semidirect` $T$ $e$ `he` is finite whenever $T$ is finite. -/
@[expose] instance instFinite [Finite T] : Finite (Semidirect T e he) :=
  Finite.of_equiv (T × T) (equiv T e he).symm

/-- `Semidirect` $T$ $e$ `he` has decidable equality whenever $T$ does. -/
instance instDecidableEq [DecidableEq T] : DecidableEq (Semidirect T e he) :=
  (equiv T e he).decidableEq

/-- Coordinatewise abelian heap structure on `Semidirect` $T$ $e$ `he`. -/
instance instAbelianHeap : AbelianHeap (Semidirect T e he) where
  heapOp a b c := of ⦃a.toProd, b.toProd, c.toProd⦄
  heapOp_assoc a b c x y :=
    Semidirect.ext (AbelianHeap.heapOp_assoc a.toProd b.toProd c.toProd x.toProd y.toProd)
  heapOp_self_left a b := Semidirect.ext (AbelianHeap.heapOp_self_left a.toProd b.toProd)
  heapOp_self_right a b := Semidirect.ext (AbelianHeap.heapOp_self_right a.toProd b.toProd)
  heapOp_comm a b c := Semidirect.ext (AbelianHeap.heapOp_comm a.toProd b.toProd c.toProd)

@[simp, grind =] theorem toProd_bracket (a b c : Semidirect T e he) :
    (⦃a, b, c⦄).toProd = ⦃a.toProd, b.toProd, c.toProd⦄ := rfl

@[simp, grind =] theorem of_bracket (a b c : T × T) :
    ⦃of (e := e) (he := he) a, of b, of c⦄ = of ⦃a, b, c⦄ := rfl

/-- Canonical truss structure on `Semidirect` $T$ $e$ `he` with multiplication
`Truss.semidirectMul` $e$. -/
instance instTruss : Truss (Semidirect T e he) where
  toAbelianHeap := instAbelianHeap
  mul p q := of (semidirectMul e p.toProd q.toProd)
  mul_assoc a b c :=
    Semidirect.ext ((isTrussMul_semidirectMul he).mul_assoc a.toProd b.toProd c.toProd)
  mul_heapOp a b c d :=
    Semidirect.ext ((isTrussMul_semidirectMul he).mul_bracket a.toProd b.toProd c.toProd d.toProd)
  heapOp_mul a b c d :=
    Semidirect.ext ((isTrussMul_semidirectMul he).bracket_mul a.toProd b.toProd c.toProd d.toProd)

@[simp, grind =] theorem toProd_mul (p q : Semidirect T e he) :
    (p * q).toProd = semidirectMul e p.toProd q.toProd := rfl

@[simp, grind =] theorem mk_mul_mk (a x b y : T) :
    of (e := e) (he := he) (a, x) * of (b, y) = of (a * b, ⦃a * y, e, x * b⦄) := rfl

/-- First coordinate projection `Semidirect` $T$ $e$ `he` $\to T$ as a `TrussHom`. -/
@[expose] def fst : TrussHom (Semidirect T e he) T where
  toFun p := p.toProd.1; map_heapOp' _ _ _ := rfl; map_mul' _ _ := rfl

@[simp, grind =] theorem fst_apply (p : Semidirect T e he) :
    (fst : TrussHom (Semidirect T e he) T) p = p.toProd.1 := rfl

/-- Canonical splitting $a \mapsto (a, e)$ into `Semidirect` $T$ $e$ `he` as a `TrussHom`. -/
@[expose] def inl : TrussHom T (Semidirect T e he) where
  toFun a := of (a, e)
  map_heapOp' _ _ _ := Semidirect.ext (Prod.ext rfl (AbelianHeap.bracket_self e).symm)
  map_mul' a b := Semidirect.ext (Prod.ext rfl (by
    simp only [toProd_mul, semidirectMul_snd, he.1, he.2, AbelianHeap.bracket_self]))

@[simp, grind =] theorem inl_apply (a : T) :
    (inl : TrussHom T (Semidirect T e he)) a = of (a, e) := rfl

@[simp] theorem fst_comp_inl :
    (fst : TrussHom (Semidirect T e he) T).comp inl = TrussHom.id T :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- The pair `of` $(e, e)$ is a two-sided absorber of `Semidirect` $T$ $e$ `he`. -/
theorem isAbsorber_zero : IsAbsorber (of (e, e) : Semidirect T e he) := by
  refine ⟨fun p ↦ Semidirect.ext (Prod.ext (he.1 p.toProd.1) ?_),
    fun p ↦ Semidirect.ext (Prod.ext (he.2 p.toProd.1) ?_)⟩
  · simp only [toProd_mul, semidirectMul_snd, he.1, AbelianHeap.bracket_self]
  · simp only [toProd_mul, semidirectMul_snd, he.2, AbelianHeap.bracket_self]

/-- Canonical truss isomorphism between `Semidirect` $T$ $e$ `he` and
`TwistedProd` $T$ $e$ `he.mul_comm`. -/
@[expose] def equivTwistedProd : TrussEquiv (Semidirect T e he) (TwistedProd T e he.mul_comm) where
  toFun p := TwistedProd.of p.toProd; invFun q := of q.toProd
  left_inv _ := rfl; right_inv _ := rfl; map_heapOp' _ _ _ := rfl
  map_mul' p q := TwistedProd.ext (by
    simp only [toProd_mul, TwistedProd.toProd_mul, twistedMul_eq_semidirectMul he])

@[simp, grind =] theorem equivTwistedProd_apply (p : Semidirect T e he) :
    (equivTwistedProd : TrussEquiv (Semidirect T e he) (TwistedProd T e he.mul_comm)) p =
      TwistedProd.of p.toProd := rfl

@[simp, grind =] theorem equivTwistedProd_symm_apply (q : TwistedProd T e he.mul_comm) :
    (equivTwistedProd : TrussEquiv (Semidirect T e he) (TwistedProd T e he.mul_comm)).symm q =
      of q.toProd := rfl
end Semidirect

/-- Graph-subtruss classification for `Semidirect`: the graph $\{(f(x), x) \mid x \in T\}$ is the
carrier of a subtruss of `Semidirect` $T$ $e$ `he` if and only if $f$ is a heap homomorphism
satisfying the weight-$0$ Rota--Baxter identity
$f(x) f(y) = f(\llbracket f(x) y, e, x f(y) \rrbracket)$. -/
theorem exists_subtruss_graph_semidirect_iff {T : Type*} [Truss T] (e : T)
    (he : IsAbsorber e) (f : T → T) :
    (∃ S : Subtruss (Semidirect T e he),
        (S : Set (Semidirect T e he)) = {p | p.toProd.1 = f p.toProd.2}) ↔
      IsHeapHom f ∧ ∀ x y : T, f x * f y = f ⦃f x * y, e, x * f y⦄ :=
  exists_subtruss_graph_iff_aux Semidirect.toProd Semidirect.of (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun a x b y ↦ ⦃a * y, e, x * b⦄) (fun _ _ _ _ ↦ rfl) f

end SemidirectProduct

section SemidirectTwistedCounterexamples

/-- On `RingTruss` $\mathbb{Z}$ with non-absorber $e_0 = 1$, `Truss.semidirectMul` $e_0$ fails
associativity: $((0, 0) \odot_1 (0, 0)) \odot_1 (1, 0) = (0, -2) \ne (0, -1) =
(0, 0) \odot_1 ((0, 0) \odot_1 (1, 0))$. -/
theorem not_assoc_semidirectMul_ringTruss_int_one :
    ¬ ∀ p q r : RingTruss ℤ × RingTruss ℤ,
      semidirectMul (RingTruss.ofRing (1 : ℤ))
        (semidirectMul (RingTruss.ofRing (1 : ℤ)) p q) r =
      semidirectMul (RingTruss.ofRing (1 : ℤ)) p
        (semidirectMul (RingTruss.ofRing (1 : ℤ)) q r) := by
  intro h
  let z : RingTruss ℤ := RingTruss.ofRing 0
  let u : RingTruss ℤ := RingTruss.ofRing 1
  have hv := congrArg (fun p : RingTruss ℤ × RingTruss ℤ ↦ p.2.val) (h (z, z) (z, z) (u, z))
  simp only [z, u, semidirectMul_mk, RingTruss.ofRing_mul, RingTruss.ofRing_bracket] at hv
  revert hv
  decide

/-- On `RingTruss` $(\mathrm{Matrix}\;(\mathrm{Fin}\;2)\;(\mathrm{Fin}\;2)\;\mathbb{Z})$ with
non-central idempotent $e = E_{11}$, `Truss.twistedMul` $e$ fails associativity:
$((E_{12}, 0) \boxdot_e (0, I)) \boxdot_e (0, I) = (0, -E_{12}) \ne (0, 0) =
(E_{12}, 0) \boxdot_e ((0, I) \boxdot_e (0, I))$. -/
theorem not_assoc_twistedMul_matrix_int_e11 :
    ¬ ∀ p q r : RingTruss (Matrix (Fin 2) (Fin 2) ℤ) × RingTruss (Matrix (Fin 2) (Fin 2) ℤ),
      twistedMul (RingTruss.ofRing (Matrix.single 0 0 (1 : ℤ)))
        (twistedMul (RingTruss.ofRing (Matrix.single 0 0 (1 : ℤ))) p q) r =
      twistedMul (RingTruss.ofRing (Matrix.single 0 0 (1 : ℤ))) p
        (twistedMul (RingTruss.ofRing (Matrix.single 0 0 (1 : ℤ))) q r) := by
  intro h
  let e11 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 0 1
  let e12 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 1 1
  let a : RingTruss (Matrix (Fin 2) (Fin 2) ℤ) × RingTruss (Matrix (Fin 2) (Fin 2) ℤ) :=
    (RingTruss.ofRing e12, RingTruss.ofRing 0)
  let b : RingTruss (Matrix (Fin 2) (Fin 2) ℤ) × RingTruss (Matrix (Fin 2) (Fin 2) ℤ) :=
    (RingTruss.ofRing 0, RingTruss.ofRing 1)
  have hv := congrArg (fun p ↦ p.2.val) (h a b b)
  simp only [a, b, twistedMul_mk, RingTruss.ofRing_mul, RingTruss.ofRing_bracket,
    zero_mul, mul_zero, mul_one, sub_zero, zero_sub, add_zero] at hv
  change -(e11 * e12) = e12 * (-e11) at hv
  have h12 : e11 * e12 = e12 := by
    dsimp only [e11, e12]; rw [Matrix.single_mul_single_same, one_mul]
  have h21 : e12 * (-e11) = 0 := by
    dsimp only [e11, e12]
    rw [Matrix.mul_neg, Matrix.single_mul_single_of_ne (h := by decide), neg_zero]
  rw [h12, h21] at hv
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) hv
  simp only [Matrix.neg_apply, Matrix.zero_apply, e12, Matrix.single_apply_same] at h01
  revert h01
  decide

end SemidirectTwistedCounterexamples

section HemisemiDirectProducts

/-- The **left hemisemi-direct product** of a truss $T$ with itself, carrying the coordinatewise
abelian heap structure and multiplication $(a, x) \triangleright (b, y) := (ab, ay)$. -/
@[ext] structure LeftHemiProd (T : Type*) where
  /-- Wrap a pair in $T \times T$ into `LeftHemiProd` $T$. -/
  of ::
  /-- Extract the underlying pair in $T \times T$ from `LeftHemiProd` $T$. -/
  toProd : T × T

namespace LeftHemiProd
/-- Canonical bijection between `LeftHemiProd` $T$ and $T \times T$. -/
@[expose] def equiv (T : Type*) : LeftHemiProd T ≃ T × T := ⟨toProd, of, fun _ ↦ rfl, fun _ ↦ rfl⟩
variable {T : Type*}
@[simp, grind =] theorem equiv_apply (p : LeftHemiProd T) : equiv T p = p.toProd := rfl

@[simp, grind =] theorem equiv_symm_apply (p : T × T) : (equiv T).symm p = of p := rfl

/-- `LeftHemiProd` $T$ is nonempty whenever $T$ is nonempty. -/
@[expose] instance instNonempty [h : Nonempty T] : Nonempty (LeftHemiProd T) :=
  h.map fun t ↦ of (t, t)

/-- `LeftHemiProd` $T$ is inhabited whenever $T$ is inhabited. -/
instance instInhabited [Inhabited T] : Inhabited (LeftHemiProd T) := ⟨of (default, default)⟩

/-- `LeftHemiProd` $T$ is a subsingleton whenever $T$ is a subsingleton. -/
@[expose] instance instSubsingleton [Subsingleton T] : Subsingleton (LeftHemiProd T) :=
  (equiv T).injective.subsingleton

/-- `LeftHemiProd` $T$ is nontrivial whenever $T$ is nontrivial. -/
@[expose] instance instNontrivial [Nontrivial T] : Nontrivial (LeftHemiProd T) :=
  (equiv T).symm.injective.nontrivial

/-- `LeftHemiProd` $T$ carries a `Fintype` instance whenever $T$ does. -/
instance instFintype [Fintype T] : Fintype (LeftHemiProd T) :=
  Fintype.ofEquiv (T × T) (equiv T).symm

/-- `LeftHemiProd` $T$ is finite whenever $T$ is finite. -/
@[expose] instance instFinite [Finite T] : Finite (LeftHemiProd T) :=
  Finite.of_equiv (T × T) (equiv T).symm

/-- `LeftHemiProd` $T$ has decidable equality whenever $T$ does. -/
instance instDecidableEq [DecidableEq T] : DecidableEq (LeftHemiProd T) := (equiv T).decidableEq

/-- Coordinatewise abelian heap structure on `LeftHemiProd` $T$. -/
instance instAbelianHeap [AbelianHeap T] : AbelianHeap (LeftHemiProd T) where
  heapOp a b c := of ⦃a.toProd, b.toProd, c.toProd⦄
  heapOp_assoc a b c x y :=
    LeftHemiProd.ext (AbelianHeap.heapOp_assoc a.toProd b.toProd c.toProd x.toProd y.toProd)
  heapOp_self_left a b := LeftHemiProd.ext (AbelianHeap.heapOp_self_left a.toProd b.toProd)
  heapOp_self_right a b := LeftHemiProd.ext (AbelianHeap.heapOp_self_right a.toProd b.toProd)
  heapOp_comm a b c := LeftHemiProd.ext (AbelianHeap.heapOp_comm a.toProd b.toProd c.toProd)

@[simp, grind =] theorem toProd_bracket [AbelianHeap T] (a b c : LeftHemiProd T) :
    (⦃a, b, c⦄).toProd = ⦃a.toProd, b.toProd, c.toProd⦄ := rfl

@[simp, grind =] theorem of_bracket [AbelianHeap T] (a b c : T × T) :
    ⦃of a, of b, of c⦄ = of ⦃a, b, c⦄ := rfl

/-- Left hemisemi-direct product truss structure on `LeftHemiProd` $T$ with multiplication
$(a, x) \triangleright (b, y) = (ab, ay)$. -/
instance instTruss [Truss T] : Truss (LeftHemiProd T) where
  toAbelianHeap := instAbelianHeap
  mul p q := of (p.toProd.1 * q.toProd.1, p.toProd.1 * q.toProd.2)
  mul_assoc a b c := LeftHemiProd.ext (Prod.ext
    (mul_assoc a.toProd.1 b.toProd.1 c.toProd.1) (mul_assoc a.toProd.1 b.toProd.1 c.toProd.2))
  mul_heapOp a b c d := LeftHemiProd.ext (Prod.ext
    (mul_heapOp a.toProd.1 b.toProd.1 c.toProd.1 d.toProd.1)
    (mul_heapOp a.toProd.1 b.toProd.2 c.toProd.2 d.toProd.2))
  heapOp_mul a b c d := LeftHemiProd.ext (Prod.ext
    (heapOp_mul a.toProd.1 b.toProd.1 c.toProd.1 d.toProd.1)
    (heapOp_mul a.toProd.1 b.toProd.1 c.toProd.1 d.toProd.2))

@[simp, grind =] theorem toProd_mul [Truss T] (p q : LeftHemiProd T) :
    (p * q).toProd = (p.toProd.1 * q.toProd.1, p.toProd.1 * q.toProd.2) := rfl

@[simp, grind =] theorem mk_mul_mk [Truss T] (a x b y : T) :
    of (a, x) * of (b, y) = of (a * b, a * y) := rfl

/-- First coordinate projection `LeftHemiProd` $T \to T$ as a `TrussHom`. -/
@[expose] def fst [Truss T] : TrussHom (LeftHemiProd T) T where
  toFun p := p.toProd.1; map_heapOp' _ _ _ := rfl; map_mul' _ _ := rfl

@[simp, grind =] theorem fst_apply [Truss T] (p : LeftHemiProd T) :
    (fst : TrussHom (LeftHemiProd T) T) p = p.toProd.1 := rfl

variable (T) in
/-- Diagonal embedding $a \mapsto (a, a)$ as a `TrussHom` $T \to \mathrm{LeftHemiProd}\;T$. -/
@[expose] def diag [Truss T] : TrussHom T (LeftHemiProd T) where
  toFun a := of (a, a); map_heapOp' _ _ _ := rfl; map_mul' _ _ := rfl

@[simp, grind =] theorem diag_apply [Truss T] (a : T) : diag T a = of (a, a) := rfl

@[simp] theorem fst_comp_diag [Truss T] :
    (fst : TrussHom (LeftHemiProd T) T).comp (diag T) = TrussHom.id T :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Whenever $e \in T$ is a two-sided absorber, `of` $(e, e)$ is the two-sided absorber of
`LeftHemiProd` $T$. -/
theorem isAbsorber_zero [Truss T] {e : T} (he : IsAbsorber e) :
    IsAbsorber (of (e, e) : LeftHemiProd T) :=
  ⟨fun p ↦ LeftHemiProd.ext (Prod.ext (he.1 p.toProd.1) (he.1 p.toProd.2)),
   fun p ↦ LeftHemiProd.ext (Prod.ext (he.2 p.toProd.1) (he.2 p.toProd.1))⟩
end LeftHemiProd

/-- The **right hemisemi-direct product** of a truss $T$ with itself, carrying the coordinatewise
abelian heap structure and multiplication $(a, x) \triangleleft (b, y) := (ab, xb)$. -/
@[ext] structure RightHemiProd (T : Type*) where
  /-- Wrap a pair in $T \times T$ into `RightHemiProd` $T$. -/
  of ::
  /-- Extract the underlying pair in $T \times T$ from `RightHemiProd` $T$. -/
  toProd : T × T

namespace RightHemiProd
/-- Canonical bijection between `RightHemiProd` $T$ and $T \times T$. -/
@[expose] def equiv (T : Type*) : RightHemiProd T ≃ T × T := ⟨toProd, of, fun _ ↦ rfl, fun _ ↦ rfl⟩
variable {T : Type*}
@[simp, grind =] theorem equiv_apply (p : RightHemiProd T) : equiv T p = p.toProd := rfl

@[simp, grind =] theorem equiv_symm_apply (p : T × T) : (equiv T).symm p = of p := rfl

/-- `RightHemiProd` $T$ is nonempty whenever $T$ is nonempty. -/
@[expose] instance instNonempty [h : Nonempty T] : Nonempty (RightHemiProd T) :=
  h.map fun t ↦ of (t, t)

/-- `RightHemiProd` $T$ is inhabited whenever $T$ is inhabited. -/
instance instInhabited [Inhabited T] : Inhabited (RightHemiProd T) := ⟨of (default, default)⟩

/-- `RightHemiProd` $T$ is a subsingleton whenever $T$ is a subsingleton. -/
@[expose] instance instSubsingleton [Subsingleton T] : Subsingleton (RightHemiProd T) :=
  (equiv T).injective.subsingleton

/-- `RightHemiProd` $T$ is nontrivial whenever $T$ is nontrivial. -/
@[expose] instance instNontrivial [Nontrivial T] : Nontrivial (RightHemiProd T) :=
  (equiv T).symm.injective.nontrivial

/-- `RightHemiProd` $T$ carries a `Fintype` instance whenever $T$ does. -/
instance instFintype [Fintype T] : Fintype (RightHemiProd T) :=
  Fintype.ofEquiv (T × T) (equiv T).symm

/-- `RightHemiProd` $T$ is finite whenever $T$ is finite. -/
@[expose] instance instFinite [Finite T] : Finite (RightHemiProd T) :=
  Finite.of_equiv (T × T) (equiv T).symm

/-- `RightHemiProd` $T$ has decidable equality whenever $T$ does. -/
instance instDecidableEq [DecidableEq T] : DecidableEq (RightHemiProd T) := (equiv T).decidableEq

/-- Coordinatewise abelian heap structure on `RightHemiProd` $T$. -/
instance instAbelianHeap [AbelianHeap T] : AbelianHeap (RightHemiProd T) where
  heapOp a b c := of ⦃a.toProd, b.toProd, c.toProd⦄
  heapOp_assoc a b c x y :=
    RightHemiProd.ext (AbelianHeap.heapOp_assoc a.toProd b.toProd c.toProd x.toProd y.toProd)
  heapOp_self_left a b := RightHemiProd.ext (AbelianHeap.heapOp_self_left a.toProd b.toProd)
  heapOp_self_right a b := RightHemiProd.ext (AbelianHeap.heapOp_self_right a.toProd b.toProd)
  heapOp_comm a b c := RightHemiProd.ext (AbelianHeap.heapOp_comm a.toProd b.toProd c.toProd)

@[simp, grind =] theorem toProd_bracket [AbelianHeap T] (a b c : RightHemiProd T) :
    (⦃a, b, c⦄).toProd = ⦃a.toProd, b.toProd, c.toProd⦄ := rfl

@[simp, grind =] theorem of_bracket [AbelianHeap T] (a b c : T × T) :
    ⦃of a, of b, of c⦄ = of ⦃a, b, c⦄ := rfl

/-- Right hemisemi-direct product truss structure on `RightHemiProd` $T$ with multiplication
$(a, x) \triangleleft (b, y) = (ab, xb)$. -/
instance instTruss [Truss T] : Truss (RightHemiProd T) where
  toAbelianHeap := instAbelianHeap
  mul p q := of (p.toProd.1 * q.toProd.1, p.toProd.2 * q.toProd.1)
  mul_assoc a b c := RightHemiProd.ext (Prod.ext
    (mul_assoc a.toProd.1 b.toProd.1 c.toProd.1) (mul_assoc a.toProd.2 b.toProd.1 c.toProd.1))
  mul_heapOp a b c d := RightHemiProd.ext (Prod.ext
    (mul_heapOp a.toProd.1 b.toProd.1 c.toProd.1 d.toProd.1)
    (mul_heapOp a.toProd.2 b.toProd.1 c.toProd.1 d.toProd.1))
  heapOp_mul a b c d := RightHemiProd.ext (Prod.ext
    (heapOp_mul a.toProd.1 b.toProd.1 c.toProd.1 d.toProd.1)
    (heapOp_mul a.toProd.2 b.toProd.2 c.toProd.2 d.toProd.1))

@[simp, grind =] theorem toProd_mul [Truss T] (p q : RightHemiProd T) :
    (p * q).toProd = (p.toProd.1 * q.toProd.1, p.toProd.2 * q.toProd.1) := rfl

@[simp, grind =] theorem mk_mul_mk [Truss T] (a x b y : T) :
    of (a, x) * of (b, y) = of (a * b, x * b) := rfl

/-- First coordinate projection `RightHemiProd` $T \to T$ as a `TrussHom`. -/
@[expose] def fst [Truss T] : TrussHom (RightHemiProd T) T where
  toFun p := p.toProd.1; map_heapOp' _ _ _ := rfl; map_mul' _ _ := rfl

@[simp, grind =] theorem fst_apply [Truss T] (p : RightHemiProd T) :
    (fst : TrussHom (RightHemiProd T) T) p = p.toProd.1 := rfl

variable (T) in
/-- Diagonal embedding $a \mapsto (a, a)$ as a `TrussHom` $T \to \mathrm{RightHemiProd}\;T$. -/
@[expose] def diag [Truss T] : TrussHom T (RightHemiProd T) where
  toFun a := of (a, a); map_heapOp' _ _ _ := rfl; map_mul' _ _ := rfl

@[simp, grind =] theorem diag_apply [Truss T] (a : T) : diag T a = of (a, a) := rfl

@[simp] theorem fst_comp_diag [Truss T] :
    (fst : TrussHom (RightHemiProd T) T).comp (diag T) = TrussHom.id T :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Whenever $e \in T$ is a two-sided absorber, `of` $(e, e)$ is the two-sided absorber of
`RightHemiProd` $T$. -/
theorem isAbsorber_zero [Truss T] {e : T} (he : IsAbsorber e) :
    IsAbsorber (of (e, e) : RightHemiProd T) :=
  ⟨fun p ↦ RightHemiProd.ext (Prod.ext (he.1 p.toProd.1) (he.1 p.toProd.1)),
   fun p ↦ RightHemiProd.ext (Prod.ext (he.2 p.toProd.1) (he.2 p.toProd.2))⟩
end RightHemiProd

/-- The **medium hemisemi-direct product** of a truss $T$ with itself, carrying the coordinatewise
abelian heap structure and multiplication $(a, x) \triangle (b, y) := (ab, xy)$ (isomorphic to the
direct product truss $T \times T$). -/
@[ext] structure MediumProd (T : Type*) where
  /-- Wrap a pair in $T \times T$ into `MediumProd` $T$. -/
  of ::
  /-- Extract the underlying pair in $T \times T$ from `MediumProd` $T$. -/
  toProd : T × T

namespace MediumProd
/-- Canonical bijection between `MediumProd` $T$ and $T \times T$. -/
@[expose] def equiv (T : Type*) : MediumProd T ≃ T × T := ⟨toProd, of, fun _ ↦ rfl, fun _ ↦ rfl⟩
variable {T : Type*}
@[simp, grind =] theorem equiv_apply (p : MediumProd T) : equiv T p = p.toProd := rfl

@[simp, grind =] theorem equiv_symm_apply (p : T × T) : (equiv T).symm p = of p := rfl

/-- `MediumProd` $T$ is nonempty whenever $T$ is nonempty. -/
@[expose] instance instNonempty [h : Nonempty T] : Nonempty (MediumProd T) :=
  h.map fun t ↦ of (t, t)

/-- `MediumProd` $T$ is inhabited whenever $T$ is inhabited. -/
instance instInhabited [Inhabited T] : Inhabited (MediumProd T) := ⟨of (default, default)⟩

/-- `MediumProd` $T$ is a subsingleton whenever $T$ is a subsingleton. -/
@[expose] instance instSubsingleton [Subsingleton T] : Subsingleton (MediumProd T) :=
  (equiv T).injective.subsingleton

/-- `MediumProd` $T$ is nontrivial whenever $T$ is nontrivial. -/
@[expose] instance instNontrivial [Nontrivial T] : Nontrivial (MediumProd T) :=
  (equiv T).symm.injective.nontrivial

/-- `MediumProd` $T$ carries a `Fintype` instance whenever $T$ does. -/
instance instFintype [Fintype T] : Fintype (MediumProd T) := Fintype.ofEquiv (T × T) (equiv T).symm

/-- `MediumProd` $T$ is finite whenever $T$ is finite. -/
@[expose] instance instFinite [Finite T] : Finite (MediumProd T) :=
  Finite.of_equiv (T × T) (equiv T).symm

/-- `MediumProd` $T$ has decidable equality whenever $T$ does. -/
instance instDecidableEq [DecidableEq T] : DecidableEq (MediumProd T) := (equiv T).decidableEq

/-- Coordinatewise abelian heap structure on `MediumProd` $T$. -/
instance instAbelianHeap [AbelianHeap T] : AbelianHeap (MediumProd T) where
  heapOp a b c := of ⦃a.toProd, b.toProd, c.toProd⦄
  heapOp_assoc a b c x y :=
    MediumProd.ext (AbelianHeap.heapOp_assoc a.toProd b.toProd c.toProd x.toProd y.toProd)
  heapOp_self_left a b := MediumProd.ext (AbelianHeap.heapOp_self_left a.toProd b.toProd)
  heapOp_self_right a b := MediumProd.ext (AbelianHeap.heapOp_self_right a.toProd b.toProd)
  heapOp_comm a b c := MediumProd.ext (AbelianHeap.heapOp_comm a.toProd b.toProd c.toProd)

@[simp, grind =] theorem toProd_bracket [AbelianHeap T] (a b c : MediumProd T) :
    (⦃a, b, c⦄).toProd = ⦃a.toProd, b.toProd, c.toProd⦄ := rfl

@[simp, grind =] theorem of_bracket [AbelianHeap T] (a b c : T × T) :
    ⦃of a, of b, of c⦄ = of ⦃a, b, c⦄ := rfl

/-- Medium hemisemi-direct product truss structure on `MediumProd` $T$ with coordinatewise
multiplication $(a, x) \triangle (b, y) = (ab, xy)$. -/
instance instTruss [Truss T] : Truss (MediumProd T) where
  toAbelianHeap := instAbelianHeap
  mul p q := of (p.toProd.1 * q.toProd.1, p.toProd.2 * q.toProd.2)
  mul_assoc a b c := MediumProd.ext (Prod.ext
    (mul_assoc a.toProd.1 b.toProd.1 c.toProd.1) (mul_assoc a.toProd.2 b.toProd.2 c.toProd.2))
  mul_heapOp a b c d := MediumProd.ext (Prod.ext
    (mul_heapOp a.toProd.1 b.toProd.1 c.toProd.1 d.toProd.1)
    (mul_heapOp a.toProd.2 b.toProd.2 c.toProd.2 d.toProd.2))
  heapOp_mul a b c d := MediumProd.ext (Prod.ext
    (heapOp_mul a.toProd.1 b.toProd.1 c.toProd.1 d.toProd.1)
    (heapOp_mul a.toProd.2 b.toProd.2 c.toProd.2 d.toProd.2))

@[simp, grind =] theorem toProd_mul [Truss T] (p q : MediumProd T) :
    (p * q).toProd = (p.toProd.1 * q.toProd.1, p.toProd.2 * q.toProd.2) := rfl

@[simp, grind =] theorem mk_mul_mk [Truss T] (a x b y : T) :
    of (a, x) * of (b, y) = of (a * b, x * y) := rfl

/-- Canonical truss isomorphism between `MediumProd` $T$ and the direct product truss
$T \times T$. -/
@[expose] def trussEquivProd [Truss T] : TrussEquiv (MediumProd T) (T × T) where
  toEquiv := equiv T; map_heapOp' _ _ _ := rfl; map_mul' _ _ := rfl

@[simp, grind =] theorem trussEquivProd_apply [Truss T] (p : MediumProd T) :
    (trussEquivProd : TrussEquiv (MediumProd T) (T × T)) p = p.toProd := rfl

@[simp, grind =] theorem trussEquivProd_symm_apply [Truss T] (p : T × T) :
    (trussEquivProd : TrussEquiv (MediumProd T) (T × T)).symm p = of p := rfl

/-- First coordinate projection `MediumProd` $T \to T$ as a `TrussHom`. -/
@[expose] def fst [Truss T] : TrussHom (MediumProd T) T where
  toFun p := p.toProd.1; map_heapOp' _ _ _ := rfl; map_mul' _ _ := rfl

@[simp, grind =] theorem fst_apply [Truss T] (p : MediumProd T) :
    (fst : TrussHom (MediumProd T) T) p = p.toProd.1 := rfl

/-- Second coordinate projection `MediumProd` $T \to T$ as a `TrussHom`. -/
@[expose] def snd [Truss T] : TrussHom (MediumProd T) T where
  toFun p := p.toProd.2; map_heapOp' _ _ _ := rfl; map_mul' _ _ := rfl

@[simp, grind =] theorem snd_apply [Truss T] (p : MediumProd T) :
    (snd : TrussHom (MediumProd T) T) p = p.toProd.2 := rfl

variable (T) in
/-- Diagonal embedding $a \mapsto (a, a)$ as a `TrussHom` $T \to \mathrm{MediumProd}\;T$. -/
@[expose] def diag [Truss T] : TrussHom T (MediumProd T) where
  toFun a := of (a, a); map_heapOp' _ _ _ := rfl; map_mul' _ _ := rfl

@[simp, grind =] theorem diag_apply [Truss T] (a : T) : diag T a = of (a, a) := rfl

@[simp] theorem fst_comp_diag [Truss T] :
    (fst : TrussHom (MediumProd T) T).comp (diag T) = TrussHom.id T :=
  DFunLike.ext _ _ fun _ ↦ rfl

@[simp] theorem snd_comp_diag [Truss T] :
    (snd : TrussHom (MediumProd T) T).comp (diag T) = TrussHom.id T :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Whenever $e \in T$ is a two-sided absorber, `of` $(e, e)$ is the two-sided absorber of
`MediumProd` $T$. -/
theorem isAbsorber_zero [Truss T] {e : T} (he : IsAbsorber e) :
    IsAbsorber (of (e, e) : MediumProd T) :=
  ⟨fun p ↦ MediumProd.ext (Prod.ext (he.1 p.toProd.1) (he.1 p.toProd.2)),
   fun p ↦ MediumProd.ext (Prod.ext (he.2 p.toProd.1) (he.2 p.toProd.2))⟩
end MediumProd

/-- On `RingTruss` $\mathbb{Z}$, the second coordinate projection on `LeftHemiProd` fails to be a
truss homomorphism, since $\mathrm{pr}_2((0, 1) \triangleright (1, 1)) = 0 \ne 1 = 1 \cdot 1$. -/
theorem not_isTrussHom_snd_leftHemiProd_int :
    ¬ IsTrussHom (fun p : LeftHemiProd (RingTruss ℤ) ↦ p.toProd.2) := by
  intro h
  have hv := congrArg RingTruss.val
    (h.map_mul (LeftHemiProd.of (RingTruss.ofRing 0, RingTruss.ofRing 1))
      (LeftHemiProd.of (RingTruss.ofRing 1, RingTruss.ofRing 1)))
  simp only [LeftHemiProd.mk_mul_mk, RingTruss.val_mul] at hv
  revert hv
  decide

/-- On `RingTruss` $\mathbb{Z}$, the second coordinate projection on `RightHemiProd` fails to be a
truss homomorphism, since $\mathrm{pr}_2((1, 1) \triangleleft (0, 1)) = 0 \ne 1 = 1 \cdot 1$. -/
theorem not_isTrussHom_snd_rightHemiProd_int :
    ¬ IsTrussHom (fun p : RightHemiProd (RingTruss ℤ) ↦ p.toProd.2) := by
  intro h
  have hv := congrArg RingTruss.val
    (h.map_mul (RightHemiProd.of (RingTruss.ofRing 1, RingTruss.ofRing 1))
      (RightHemiProd.of (RingTruss.ofRing 0, RingTruss.ofRing 1)))
  simp only [RightHemiProd.mk_mul_mk, RingTruss.val_mul] at hv
  revert hv
  decide

/-- Graph-subtruss classification for `LeftHemiProd`: the graph $\{(f(x), x) \mid x \in T\}$ is the
carrier of a subtruss of `LeftHemiProd` $T$ if and only if $f$ is a heap homomorphism satisfying
the left averaging identity $f(x) f(y) = f(f(x) y)$. -/
theorem exists_subtruss_graph_leftHemiProd_iff {T : Type*} [Truss T] (f : T → T) :
    (∃ S : Subtruss (LeftHemiProd T),
        (S : Set (LeftHemiProd T)) = {p | p.toProd.1 = f p.toProd.2}) ↔
      IsHeapHom f ∧ ∀ x y : T, f x * f y = f (f x * y) :=
  exists_subtruss_graph_iff_aux LeftHemiProd.toProd LeftHemiProd.of (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun a _ _ y ↦ a * y) (fun _ _ _ _ ↦ rfl) f

/-- Graph-subtruss classification for `RightHemiProd`: the graph $\{(f(x), x) \mid x \in T\}$ is
the carrier of a subtruss of `RightHemiProd` $T$ if and only if $f$ is a heap homomorphism
satisfying the right averaging identity $f(x) f(y) = f(x f(y))$. -/
theorem exists_subtruss_graph_rightHemiProd_iff {T : Type*} [Truss T] (f : T → T) :
    (∃ S : Subtruss (RightHemiProd T),
        (S : Set (RightHemiProd T)) = {p | p.toProd.1 = f p.toProd.2}) ↔
      IsHeapHom f ∧ ∀ x y : T, f x * f y = f (x * f y) :=
  exists_subtruss_graph_iff_aux RightHemiProd.toProd RightHemiProd.of (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ x b _ ↦ x * b) (fun _ _ _ _ ↦ rfl) f

/-- Graph-subtruss classification for `MediumProd`: the graph $\{(f(x), x) \mid x \in T\}$ is the
carrier of a subtruss of `MediumProd` $T$ if and only if $f$ is a heap homomorphism preserving
multiplication, i.e., $f(x) f(y) = f(x y)$. -/
theorem exists_subtruss_graph_mediumProd_iff {T : Type*} [Truss T] (f : T → T) :
    (∃ S : Subtruss (MediumProd T),
        (S : Set (MediumProd T)) = {p | p.toProd.1 = f p.toProd.2}) ↔
      IsHeapHom f ∧ ∀ x y : T, f x * f y = f (x * y) :=
  exists_subtruss_graph_iff_aux MediumProd.toProd MediumProd.of (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ x _ y ↦ x * y) (fun _ _ _ _ ↦ rfl) f

end HemisemiDirectProducts

end Truss

end PaperLib
