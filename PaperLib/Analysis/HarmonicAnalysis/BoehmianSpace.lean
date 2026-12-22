module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Abstract Mikusiński Boehmian Spaces

This module formalizes the abstract algebraic and convergence construction of Boehmian spaces due
to J. Mikusiński and P. Mikusiński (*Quotients de suites et leurs applications dans l'analyse
fonctionnelle*, C. R. Acad. Sci. Paris Sér. I Math. **293** (1981), 463–464; P. Mikusiński,
*Convergence of Boehmians*, Japan. J. Math. **9** (1983), 169–179; *Boehmians and generalized
functions*, Acta Math. Hungar. **51** (1988), 159–179).

Given an additive commutative group $G$, a commutative semigroup $(S, \cdot)$ acting additively
and associatively on $G$ (`HarmonicAnalysis.IsSemigroupAction`), and a family $\Delta$ of
delta sequences (`HarmonicAnalysis.IsDeltaFamily`: nonempty, closed under termwise semigroup
multiplication, and satisfying sequence cancellation), a *quotient of sequences* is a pair
$(f_n, \varphi_n)$ with $f_n \in G$, $\varphi \in \Delta$, and
$\varphi_n \cdot f_m = \varphi_m \cdot f_n$ for all $m, n \in \mathbb{N}$. Two quotients
$(f_n, \varphi_n)$ and $(g_n, \psi_n)$ are equivalent iff
$\psi_n \cdot f_m = \varphi_m \cdot g_n$ for all $m, n \in \mathbb{N}$ (equivalently, along the
diagonal $m = n$).

## Main declarations

* `HarmonicAnalysis.IsSemigroupAction`: distributive associative action of a commutative
  semigroup `S` on an additive commutative group `G`.
* `HarmonicAnalysis.IsDeltaFamily`: nonempty, product-closed, cancellative family `Δ` of
  sequences in `S`.
* `HarmonicAnalysis.BoehmianPair`, `HarmonicAnalysis.Boehmian`: quotients of sequences and the
  Boehmian quotient space `Boehmian G Δ`, with `AddCommGroup`, `Module`, `SMul S`, and
  (when `G = S` is a `NonUnitalCommRing`) `NonUnitalCommRing` instances.
* `HarmonicAnalysis.BoehmianPair.equiv_iff_diag`: characterization of equivalence by the diagonal
  condition `∀ n, ψ n • f n = φ n • g n`.
* `HarmonicAnalysis.Boehmian.embed`, `HarmonicAnalysis.Boehmian.embed_injective`: canonical
  injective embedding `G →+ Boehmian G Δ`.
* `HarmonicAnalysis.Boehmian.IsDeltaConvergent`,
  `HarmonicAnalysis.Boehmian.IsCapDeltaConvergent`: $\delta$-convergence and $\Delta$-convergence
  on `Boehmian G Δ` when `G` is a topological space.
* `HarmonicAnalysis.Boehmian.map`: functorial lift of compatible additive and semigroup
  homomorphisms between Boehmian spaces.

## References

* S. K. Panchal, Pravinkumar V. Dole, *Linear Canonical Transform On Boehmian Space*,
  arXiv:1710.04864 (2017) (source licensed under CC BY 4.0).
-/

universe u v w

namespace HarmonicAnalysis

public section

/-- Distributive and associative action of a commutative semigroup `S` on an additive commutative
group `G`. -/
class IsSemigroupAction (S : Type v) (G : Type u) [CommSemigroup S] [AddCommGroup G]
    [SMul S G] : Prop where
  /-- Action preserves `0`. -/
  smul_zero : ∀ s : S, s • (0 : G) = 0
  /-- Action distributes over addition in `G`. -/
  smul_add : ∀ (s : S) (x y : G), s • (x + y) = s • x + s • y
  /-- Semigroup multiplication is compatible with iterated action. -/
  mul_smul : ∀ (s t : S) (x : G), (s * t) • x = s • (t • x)

section ActionLemmas

variable {S : Type v} {G : Type u} [CommSemigroup S] [AddCommGroup G] [SMul S G]
  [IsSemigroupAction S G]

@[simp]
theorem smul_zero_of_semigroup (s : S) : s • (0 : G) = 0 :=
  IsSemigroupAction.smul_zero s

theorem smul_add_of_semigroup (s : S) (x y : G) : s • (x + y) = s • x + s • y :=
  IsSemigroupAction.smul_add s x y

theorem mul_smul_of_semigroup (s t : S) (x : G) : (s * t) • x = s • (t • x) :=
  IsSemigroupAction.mul_smul s t x

theorem smul_neg_of_semigroup (s : S) (x : G) : s • (-x) = -(s • x) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← smul_add_of_semigroup, neg_add_cancel, smul_zero_of_semigroup]

theorem smul_sub_of_semigroup (s : S) (x y : G) : s • (x - y) = s • x - s • y := by
  rw [sub_eq_add_neg, smul_add_of_semigroup, smul_neg_of_semigroup, ← sub_eq_add_neg]

theorem smul_comm_of_semigroup (s t : S) (x : G) : s • (t • x) = t • (s • x) := by
  rw [← mul_smul_of_semigroup, mul_comm, mul_smul_of_semigroup]

end ActionLemmas

/-- Any non-unital commutative ring acts on itself via multiplication as a semigroup action. -/
instance instIsSemigroupActionSelf (S : Type u) [NonUnitalCommRing S] :
    IsSemigroupAction S S where
  smul_zero s := mul_zero s
  smul_add s x y := left_distrib s x y
  mul_smul s t x := mul_assoc s t x

/-- A family `Δ ⊆ (ℕ → S)` of delta sequences for `G`: nonempty, closed under termwise semigroup
multiplication, and cancellative on `G`. -/
class IsDeltaFamily (G : Type u) {S : Type v} [CommSemigroup S] [AddCommGroup G] [SMul S G]
    (Δ : Set (ℕ → S)) : Prop where
  /-- There exists at least one delta sequence in `Δ`. -/
  nonempty : Δ.Nonempty
  /-- The termwise product of two delta sequences lies in `Δ`. -/
  mul_mem : ∀ {φ ψ : ℕ → S}, φ ∈ Δ → ψ ∈ Δ → (fun n ↦ φ n * ψ n) ∈ Δ
  /-- Cancellation: if `φ n • x = φ n • y` for all `n`, then `x = y`. -/
  cancel : ∀ {φ : ℕ → S}, φ ∈ Δ → ∀ {x y : G}, (∀ n : ℕ, φ n • x = φ n • y) → x = y

/-- A quotient pair `(num, den)` representing a Boehmian in `Boehmian G Δ`, consisting of a
numerator sequence `num : ℕ → G` and a delta denominator sequence `den ∈ Δ` satisfying the
cross-compatibility condition `den n • num m = den m • num n`. -/
@[ext]
structure BoehmianPair (G : Type u) {S : Type v} [CommSemigroup S] [AddCommGroup G] [SMul S G]
    (Δ : Set (ℕ → S)) where
  /-- Numerator sequence in `G`. -/
  num : ℕ → G
  /-- Denominator delta sequence in `S`. -/
  den : ℕ → S
  /-- Membership of the denominator sequence in `Δ`. -/
  den_mem : den ∈ Δ
  /-- Quotient cross-compatibility condition. -/
  compat : ∀ m n : ℕ, den n • num m = den m • num n

namespace BoehmianPair

section PairVars

variable {G : Type u} {S : Type v} [CommSemigroup S] [AddCommGroup G] [SMul S G]
  {Δ : Set (ℕ → S)}

/-- Equivalence of two Boehmian quotient pairs: `q.den n • p.num m = p.den m • q.num n` for
all `m, n : ℕ`. -/
@[expose] def Equiv (p q : BoehmianPair G Δ) : Prop :=
  ∀ m n : ℕ, q.den n • p.num m = p.den m • q.num n

theorem equiv_def (p q : BoehmianPair G Δ) :
    Equiv p q = ∀ m n : ℕ, q.den n • p.num m = p.den m • q.num n := rfl

theorem equiv_iff (p q : BoehmianPair G Δ) :
    p.Equiv q ↔ ∀ m n : ℕ, q.den n • p.num m = p.den m • q.num n := Iff.rfl

section Equivalence

variable [IsSemigroupAction S G] [IsDeltaFamily G Δ]

/-- Diagonal characterization of Boehmian pair equivalence: `p.Equiv q` holds iff
`q.den n • p.num n = p.den n • q.num n` for every `n : ℕ`. -/
theorem equiv_iff_diag (p q : BoehmianPair G Δ) :
    p.Equiv q ↔ ∀ n : ℕ, q.den n • p.num n = p.den n • q.num n := by
  refine ⟨fun h n ↦ h n n, fun hdiag m n ↦ ?_⟩
  apply IsDeltaFamily.cancel (G := G) (IsDeltaFamily.mul_mem (G := G) p.den_mem q.den_mem)
  intro k
  calc
    (p.den k * q.den k) • (q.den n • p.num m)
        = q.den k • (q.den n • (p.den k • p.num m)) := by
          rw [mul_smul_of_semigroup, smul_comm_of_semigroup (p.den k) (q.den k),
            smul_comm_of_semigroup (p.den k) (q.den n)]
    _ = q.den k • (q.den n • (p.den m • p.num k)) := by rw [p.compat m k]
    _ = p.den m • (q.den n • (q.den k • p.num k)) := by
          rw [smul_comm_of_semigroup (q.den n) (p.den m),
            smul_comm_of_semigroup (q.den k) (p.den m),
            smul_comm_of_semigroup (q.den n) (q.den k)]
    _ = p.den m • (q.den n • (p.den k • q.num k)) := by rw [hdiag k]
    _ = p.den m • (p.den k • (q.den n • q.num k)) := by
          rw [smul_comm_of_semigroup (q.den n) (p.den k)]
    _ = p.den m • (p.den k • (q.den k • q.num n)) := by rw [q.compat k n]
    _ = (p.den k * q.den k) • (p.den m • q.num n) := by
          rw [mul_smul_of_semigroup, smul_comm_of_semigroup (q.den k) (p.den m),
            smul_comm_of_semigroup (p.den k) (p.den m)]

omit [IsSemigroupAction S G] [IsDeltaFamily G Δ] in
theorem equiv_refl (p : BoehmianPair G Δ) : p.Equiv p :=
  fun m n ↦ p.compat m n

omit [IsSemigroupAction S G] [IsDeltaFamily G Δ] in
theorem equiv_symm {p q : BoehmianPair G Δ} (h : p.Equiv q) : q.Equiv p :=
  fun m n ↦ (h n m).symm

theorem equiv_trans {p q r : BoehmianPair G Δ} (hpq : p.Equiv q) (hqr : q.Equiv r) :
    p.Equiv r := by
  intro m n
  apply IsDeltaFamily.cancel (G := G) q.den_mem
  intro k
  calc
    q.den k • (r.den n • p.num m) = r.den n • (q.den k • p.num m) :=
      smul_comm_of_semigroup _ _ _
    _ = r.den n • (p.den m • q.num k) := by rw [hpq m k]
    _ = p.den m • (r.den n • q.num k) := smul_comm_of_semigroup _ _ _
    _ = p.den m • (q.den k • r.num n) := by rw [hqr k n]
    _ = q.den k • (p.den m • r.num n) := smul_comm_of_semigroup _ _ _

end Equivalence

end PairVars

/-- Canonical setoid on `BoehmianPair G Δ`. -/
@[expose] def setoid (G : Type u) {S : Type v} [CommSemigroup S] [AddCommGroup G] [SMul S G]
    [IsSemigroupAction S G] (Δ : Set (ℕ → S)) [IsDeltaFamily G Δ] :
    Setoid (BoehmianPair G Δ) where
  r := Equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

instance instSetoid (G : Type u) {S : Type v} [CommSemigroup S] [AddCommGroup G]
    [SMul S G] [IsSemigroupAction S G] (Δ : Set (ℕ → S)) [IsDeltaFamily G Δ] :
    Setoid (BoehmianPair G Δ) :=
  setoid G Δ

end BoehmianPair

/-- The Mikusiński Boehmian quotient space `Boehmian G Δ` associated to an action of `S` on `G`
and a delta sequence family `Δ ⊆ (ℕ → S)`. -/
@[expose] def Boehmian (G : Type u) {S : Type v} [CommSemigroup S] [AddCommGroup G] [SMul S G]
    [IsSemigroupAction S G] (Δ : Set (ℕ → S)) [IsDeltaFamily G Δ] : Type max u v :=
  Quotient (BoehmianPair.setoid G Δ)

namespace Boehmian

section Core

variable {G : Type u} {S : Type v} [CommSemigroup S] [AddCommGroup G] [SMul S G]
  [IsSemigroupAction S G] {Δ : Set (ℕ → S)} [IsDeltaFamily G Δ]

/-- Construct a Boehmian element from a compatible quotient pair `p : BoehmianPair G Δ`. -/
@[expose] def mk (p : BoehmianPair G Δ) : Boehmian G Δ :=
  Quotient.mk (BoehmianPair.setoid G Δ) p

theorem sound {p q : BoehmianPair G Δ} (h : p.Equiv q) : mk p = mk q :=
  Quotient.sound h

@[simp]
theorem eq_iff {p q : BoehmianPair G Δ} : mk p = mk q ↔ p.Equiv q :=
  Quotient.eq (r := BoehmianPair.setoid G Δ)

/-- Induction principle for `Boehmian G Δ`. -/
theorem ind {motive : Boehmian G Δ → Prop} (h : ∀ p : BoehmianPair G Δ, motive (mk p))
    (x : Boehmian G Δ) : motive x :=
  Quotient.ind h x

/-- Binary induction principle for `Boehmian G Δ`. -/
theorem ind₂ {motive : Boehmian G Δ → Boehmian G Δ → Prop}
    (h : ∀ p q : BoehmianPair G Δ, motive (mk p) (mk q)) (x y : Boehmian G Δ) : motive x y :=
  Quotient.ind₂ h x y

/-- Lift a function from `BoehmianPair G Δ` to `Boehmian G Δ`. -/
@[expose] def lift {α : Type*} (f : BoehmianPair G Δ → α)
    (hf : ∀ p q : BoehmianPair G Δ, p.Equiv q → f p = f q) : Boehmian G Δ → α :=
  Quotient.lift f hf

@[simp]
theorem lift_mk {α : Type*} (f : BoehmianPair G Δ → α)
    (hf : ∀ p q : BoehmianPair G Δ, p.Equiv q → f p = f q) (p : BoehmianPair G Δ) :
    lift f hf (mk p) = f p := rfl

/-- Canonical choice of delta sequence in `Δ` from `IsDeltaFamily.nonempty`. -/
@[expose] noncomputable def defaultDelta : ℕ → S :=
  Classical.choose (IsDeltaFamily.nonempty (G := G) (Δ := Δ))

omit [IsSemigroupAction S G] in
theorem defaultDelta_mem : (defaultDelta (G := G) (Δ := Δ)) ∈ Δ :=
  Classical.choose_spec (IsDeltaFamily.nonempty (G := G) (Δ := Δ))

omit [IsDeltaFamily G Δ] in
theorem addPair_compat (p q : BoehmianPair G Δ) (m n : ℕ) :
    (p.den n * q.den n) • (q.den m • p.num m + p.den m • q.num m) =
      (p.den m * q.den m) • (q.den n • p.num n + p.den n • q.num n) := by
  rw [smul_add_of_semigroup, smul_add_of_semigroup]
  have h1 : (p.den n * q.den n) • (q.den m • p.num m) =
      (p.den m * q.den m) • (q.den n • p.num n) := by
    calc
      (p.den n * q.den n) • (q.den m • p.num m)
          = q.den n • (q.den m • (p.den n • p.num m)) := by
            rw [mul_smul_of_semigroup, smul_comm_of_semigroup (p.den n) (q.den n),
              smul_comm_of_semigroup (p.den n) (q.den m)]
      _ = q.den n • (q.den m • (p.den m • p.num n)) := by rw [p.compat m n]
      _ = (p.den m * q.den m) • (q.den n • p.num n) := by
            rw [mul_smul_of_semigroup, smul_comm_of_semigroup (q.den n) (q.den m),
              smul_comm_of_semigroup (q.den n) (p.den m),
              smul_comm_of_semigroup (q.den m) (p.den m)]
  have h2 : (p.den n * q.den n) • (p.den m • q.num m) =
      (p.den m * q.den m) • (p.den n • q.num n) := by
    calc
      (p.den n * q.den n) • (p.den m • q.num m)
          = p.den n • (p.den m • (q.den n • q.num m)) := by
            rw [mul_smul_of_semigroup, smul_comm_of_semigroup (q.den n) (p.den m)]
      _ = p.den n • (p.den m • (q.den m • q.num n)) := by rw [q.compat m n]
      _ = (p.den m * q.den m) • (p.den n • q.num n) := by
            rw [mul_smul_of_semigroup, smul_comm_of_semigroup (p.den n) (p.den m),
              smul_comm_of_semigroup (p.den n) (q.den m),
              smul_comm_of_semigroup (p.den m) (q.den m)]
  rw [h1, h2]

theorem addPair_equiv {p₁ p₂ q₁ q₂ : BoehmianPair G Δ}
    (hp : p₁.Equiv p₂) (hq : q₁.Equiv q₂) :
    BoehmianPair.Equiv
      ⟨fun n ↦ q₁.den n • p₁.num n + p₁.den n • q₁.num n,
        fun n ↦ p₁.den n * q₁.den n,
        IsDeltaFamily.mul_mem (G := G) p₁.den_mem q₁.den_mem, addPair_compat p₁ q₁⟩
      ⟨fun n ↦ q₂.den n • p₂.num n + p₂.den n • q₂.num n,
        fun n ↦ p₂.den n * q₂.den n,
        IsDeltaFamily.mul_mem (G := G) p₂.den_mem q₂.den_mem, addPair_compat p₂ q₂⟩ := by
  intro m n
  simp only [smul_add_of_semigroup]
  have h1 : (p₂.den n * q₂.den n) • (q₁.den m • p₁.num m) =
      (p₁.den m * q₁.den m) • (q₂.den n • p₂.num n) := by
    calc
      (p₂.den n * q₂.den n) • (q₁.den m • p₁.num m)
          = q₂.den n • (q₁.den m • (p₂.den n • p₁.num m)) := by
            rw [mul_smul_of_semigroup, smul_comm_of_semigroup (p₂.den n) (q₂.den n),
              smul_comm_of_semigroup (p₂.den n) (q₁.den m)]
      _ = q₂.den n • (q₁.den m • (p₁.den m • p₂.num n)) := by rw [hp m n]
      _ = (p₁.den m * q₁.den m) • (q₂.den n • p₂.num n) := by
            rw [mul_smul_of_semigroup, smul_comm_of_semigroup (q₂.den n) (q₁.den m),
              smul_comm_of_semigroup (q₂.den n) (p₁.den m),
              smul_comm_of_semigroup (q₁.den m) (p₁.den m)]
  have h2 : (p₂.den n * q₂.den n) • (p₁.den m • q₁.num m) =
      (p₁.den m * q₁.den m) • (p₂.den n • q₂.num n) := by
    calc
      (p₂.den n * q₂.den n) • (p₁.den m • q₁.num m)
          = p₂.den n • (p₁.den m • (q₂.den n • q₁.num m)) := by
            rw [mul_smul_of_semigroup, smul_comm_of_semigroup (q₂.den n) (p₁.den m)]
      _ = p₂.den n • (p₁.den m • (q₁.den m • q₂.num n)) := by rw [hq m n]
      _ = (p₁.den m * q₁.den m) • (p₂.den n • q₂.num n) := by
            rw [mul_smul_of_semigroup, smul_comm_of_semigroup (p₂.den n) (p₁.den m),
              smul_comm_of_semigroup (p₂.den n) (q₁.den m),
              smul_comm_of_semigroup (q₁.den m) (p₂.den n)]
  rw [h1, h2]

noncomputable instance instZero : Zero (Boehmian G Δ) :=
  ⟨mk ⟨fun _ ↦ 0, defaultDelta (G := G) (Δ := Δ), defaultDelta_mem (G := G) (Δ := Δ),
    fun _ _ ↦ by simp⟩⟩

noncomputable instance instInhabited : Inhabited (Boehmian G Δ) := ⟨0⟩

@[simp]
theorem mk_zero (φ : ℕ → S) (hφ : φ ∈ Δ) :
    mk ⟨fun _ ↦ 0, φ, hφ, fun _ _ ↦ by simp⟩ = (0 : Boehmian G Δ) :=
  sound (fun _ _ ↦ by simp)

instance instAdd : Add (Boehmian G Δ) :=
  ⟨Quotient.lift₂
    (fun p q ↦ mk
      ⟨fun n ↦ q.den n • p.num n + p.den n • q.num n,
        fun n ↦ p.den n * q.den n,
        IsDeltaFamily.mul_mem (G := G) p.den_mem q.den_mem, addPair_compat p q⟩)
    (fun _ _ _ _ hp hq ↦ sound (addPair_equiv hp hq))⟩

@[simp]
theorem mk_add_mk (p q : BoehmianPair G Δ) :
    mk p + mk q = mk
      ⟨fun n ↦ q.den n • p.num n + p.den n • q.num n,
        fun n ↦ p.den n * q.den n,
        IsDeltaFamily.mul_mem (G := G) p.den_mem q.den_mem, addPair_compat p q⟩ := rfl

instance instNeg : Neg (Boehmian G Δ) :=
  ⟨Quotient.lift
    (fun p ↦ mk ⟨fun n ↦ -p.num n, p.den, p.den_mem,
      fun m n ↦ by simp only [smul_neg_of_semigroup, p.compat m n]⟩)
    (fun _ _ h ↦ sound (fun m n ↦ by simp only [smul_neg_of_semigroup, h m n]))⟩

@[simp]
theorem neg_mk (p : BoehmianPair G Δ) :
    -mk p = mk ⟨fun n ↦ -p.num n, p.den, p.den_mem,
      fun m n ↦ by simp only [smul_neg_of_semigroup, p.compat m n]⟩ := rfl

noncomputable instance instAddCommGroup : AddCommGroup (Boehmian G Δ) where
  add := (· + ·)
  add_assoc x y z := by
    induction x using ind with
    | h p =>
    induction y using ind with
    | h q =>
    induction z using ind with
    | h r =>
    simp only [mk_add_mk]
    apply sound
    intro m n
    dsimp only
    simp only [smul_add_of_semigroup]
    have h1 : (p.den n * (q.den n * r.den n)) • r.den m • q.den m • p.num m =
        (p.den m * q.den m * r.den m) • (q.den n * r.den n) • p.num n := by
      calc
        (p.den n * (q.den n * r.den n)) • r.den m • q.den m • p.num m
            = q.den n • (r.den n • (r.den m • (q.den m • (p.den n • p.num m)))) := by
              simp only [mul_smul_of_semigroup, smul_comm_of_semigroup (p.den n)]
        _ = q.den n • (r.den n • (r.den m • (q.den m • (p.den m • p.num n)))) := by
              rw [p.compat m n]
        _ = (p.den m * q.den m * r.den m) • (q.den n * r.den n) • p.num n := by
              simp only [mul_smul_of_semigroup, smul_comm_of_semigroup]
    have h2 : (p.den n * (q.den n * r.den n)) • r.den m • p.den m • q.num m =
        (p.den m * q.den m * r.den m) • p.den n • r.den n • q.num n := by
      calc
        (p.den n * (q.den n * r.den n)) • r.den m • p.den m • q.num m
            = p.den n • (r.den n • (r.den m • (p.den m • (q.den n • q.num m)))) := by
              simp only [mul_smul_of_semigroup, smul_comm_of_semigroup (q.den n)]
        _ = p.den n • (r.den n • (r.den m • (p.den m • (q.den m • q.num n)))) := by
              rw [q.compat m n]
        _ = (p.den m * q.den m * r.den m) • p.den n • r.den n • q.num n := by
              simp only [mul_smul_of_semigroup, smul_comm_of_semigroup]
    have h3 : (p.den n * (q.den n * r.den n)) • (p.den m * q.den m) • r.num m =
        (p.den m * q.den m * r.den m) • p.den n • q.den n • r.num n := by
      calc
        (p.den n * (q.den n * r.den n)) • (p.den m * q.den m) • r.num m
            = p.den n • (q.den n • (p.den m • (q.den m • (r.den n • r.num m)))) := by
              simp only [mul_smul_of_semigroup, smul_comm_of_semigroup (r.den n)]
        _ = p.den n • (q.den n • (p.den m • (q.den m • (r.den m • r.num n)))) := by
              rw [r.compat m n]
        _ = (p.den m * q.den m * r.den m) • p.den n • q.den n • r.num n := by
              simp only [mul_smul_of_semigroup, smul_comm_of_semigroup]
    rw [h1, h2, h3]
    abel
  zero := 0
  zero_add x := by
    induction x using ind with
    | h p =>
    rw [← mk_zero (defaultDelta (G := G) (Δ := Δ)) defaultDelta_mem, mk_add_mk]
    apply sound
    intro m n
    dsimp only
    simp only [smul_zero_of_semigroup, zero_add, mul_smul_of_semigroup]
    rw [smul_comm_of_semigroup (p.den n), p.compat m n]
  add_zero x := by
    induction x using ind with
    | h p =>
    rw [← mk_zero (defaultDelta (G := G) (Δ := Δ)) defaultDelta_mem, mk_add_mk]
    apply sound
    intro m n
    dsimp only
    simp only [smul_zero_of_semigroup, add_zero, mul_smul_of_semigroup]
    rw [smul_comm_of_semigroup (p.den n), p.compat m n, smul_comm_of_semigroup (p.den m)]
  neg := (- ·)
  neg_add_cancel x := by
    induction x using ind with
    | h p =>
    rw [neg_mk, mk_add_mk, ← mk_zero (defaultDelta (G := G) (Δ := Δ)) defaultDelta_mem]
    apply sound
    intro m n
    dsimp only
    simp only [smul_zero_of_semigroup, smul_neg_of_semigroup, smul_add_of_semigroup]
    exact neg_add_cancel _
  add_comm x y := by
    induction x, y using ind₂ with
    | h p q =>
    simp only [mk_add_mk]
    apply sound
    intro m n
    dsimp only
    simp only [smul_add_of_semigroup, mul_smul_of_semigroup]
    rw [add_comm (q.den n • p.den n • q.den m • p.num m) (q.den n • p.den n • p.den m • q.num m)]
    have hp := p.compat m n
    have hq := q.compat m n
    have h1 : q.den n • p.den n • p.den m • q.num m =
        p.den m • q.den m • p.den n • q.num n := by
      calc
        q.den n • p.den n • p.den m • q.num m
            = p.den n • p.den m • (q.den n • q.num m) := by
              rw [smul_comm_of_semigroup (q.den n) (p.den n),
                smul_comm_of_semigroup (q.den n) (p.den m)]
        _ = p.den n • p.den m • (q.den m • q.num n) := by rw [hq]
        _ = p.den m • q.den m • p.den n • q.num n := by
              simp only [smul_comm_of_semigroup]
    have h2 : q.den n • p.den n • q.den m • p.num m =
        p.den m • q.den m • q.den n • p.num n := by
      calc
        q.den n • p.den n • q.den m • p.num m
            = q.den n • q.den m • (p.den n • p.num m) := by
              rw [smul_comm_of_semigroup (p.den n) (q.den m)]
        _ = q.den n • q.den m • (p.den m • p.num n) := by rw [hp]
        _ = p.den m • q.den m • q.den n • p.num n := by
              simp only [smul_comm_of_semigroup]
    rw [h1, h2]
  nsmul := nsmulRec
  zsmul := zsmulRec

omit [IsDeltaFamily G Δ] in
theorem subPair_compat (p q : BoehmianPair G Δ) (m n : ℕ) :
    (p.den n * q.den n) • (q.den m • p.num m - p.den m • q.num m) =
      (p.den m * q.den m) • (q.den n • p.num n - p.den n • q.num n) := by
  have h1 : (p.den n * q.den n) • (q.den m • p.num m) =
      (p.den m * q.den m) • (q.den n • p.num n) := by
    calc
      (p.den n * q.den n) • (q.den m • p.num m)
          = q.den n • (q.den m • (p.den n • p.num m)) := by
            rw [mul_smul_of_semigroup, smul_comm_of_semigroup (p.den n) (q.den n),
              smul_comm_of_semigroup (p.den n) (q.den m)]
      _ = q.den n • (q.den m • (p.den m • p.num n)) := by rw [p.compat m n]
      _ = (p.den m * q.den m) • (q.den n • p.num n) := by
            rw [mul_smul_of_semigroup, smul_comm_of_semigroup (q.den n) (q.den m),
              smul_comm_of_semigroup (q.den n) (p.den m),
              smul_comm_of_semigroup (q.den m) (p.den m)]
  have h2 : (p.den n * q.den n) • (p.den m • q.num m) =
      (p.den m * q.den m) • (p.den n • q.num n) := by
    calc
      (p.den n * q.den n) • (p.den m • q.num m)
          = p.den n • (p.den m • (q.den n • q.num m)) := by
            rw [mul_smul_of_semigroup, smul_comm_of_semigroup (q.den n) (p.den m)]
      _ = p.den n • (p.den m • (q.den m • q.num n)) := by rw [q.compat m n]
      _ = (p.den m * q.den m) • (p.den n • q.num n) := by
            rw [mul_smul_of_semigroup, smul_comm_of_semigroup (p.den n) (p.den m),
              smul_comm_of_semigroup (p.den n) (q.den m),
              smul_comm_of_semigroup (p.den m) (q.den m)]
  rw [smul_sub_of_semigroup, smul_sub_of_semigroup, h1, h2]

@[simp]
theorem mk_sub_mk (p q : BoehmianPair G Δ) :
    mk p - mk q = mk
      ⟨fun n ↦ q.den n • p.num n - p.den n • q.num n,
        fun n ↦ p.den n * q.den n,
        IsDeltaFamily.mul_mem (G := G) p.den_mem q.den_mem, subPair_compat p q⟩ := by
  rw [sub_eq_add_neg]
  change mk p + (-mk q) = _
  rw [neg_mk, mk_add_mk]
  apply sound
  intro m n
  dsimp only
  simp only [smul_neg_of_semigroup, ← sub_eq_add_neg]
  exact subPair_compat p q m n

/-- Semigroup action of `S` on `Boehmian G Δ`. -/
instance instSMulAction : SMul S (Boehmian G Δ) :=
  ⟨fun s ↦ Quotient.lift
    (fun p ↦ mk ⟨fun n ↦ s • p.num n, p.den, p.den_mem,
      fun m n ↦ by rw [smul_comm_of_semigroup, p.compat m n, smul_comm_of_semigroup]⟩)
    (fun p q h ↦ sound (fun m n ↦ by
      change q.den n • (s • p.num m) = p.den m • (s • q.num n)
      rw [smul_comm_of_semigroup (q.den n), h m n, smul_comm_of_semigroup (p.den m)]))⟩

@[simp]
theorem smul_mk (s : S) (p : BoehmianPair G Δ) :
    s • mk p = mk ⟨fun n ↦ s • p.num n, p.den, p.den_mem,
      fun m n ↦ by rw [smul_comm_of_semigroup, p.compat m n, smul_comm_of_semigroup]⟩ := rfl

instance instIsSemigroupActionBoehmian : IsSemigroupAction S (Boehmian G Δ) where
  smul_zero s := by
    rw [← mk_zero (defaultDelta (G := G) (Δ := Δ)) defaultDelta_mem, smul_mk]
    apply sound
    intro m n
    simp
  smul_add s x y := by
    induction x, y using ind₂ with
    | h p q =>
    simp only [mk_add_mk, smul_mk]
    apply sound
    intro m n
    dsimp only
    simp only [smul_add_of_semigroup, mul_smul_of_semigroup]
    have hp : p.den n • p.num m = p.den m • p.num n := p.compat m n
    have hq : q.den n • q.num m = q.den m • q.num n := q.compat m n
    have h1 : p.den n • q.den n • s • q.den m • p.num m =
        p.den m • q.den m • q.den n • s • p.num n := by
      calc
        p.den n • q.den n • s • q.den m • p.num m
            = s • q.den n • q.den m • (p.den n • p.num m) := by
              simp only [smul_comm_of_semigroup]
        _ = s • q.den n • q.den m • (p.den m • p.num n) := by rw [hp]
        _ = p.den m • q.den m • q.den n • s • p.num n := by
              simp only [smul_comm_of_semigroup]
    have h2 : p.den n • q.den n • s • p.den m • q.num m =
        p.den m • q.den m • p.den n • s • q.num n := by
      calc
        p.den n • q.den n • s • p.den m • q.num m
            = s • p.den n • p.den m • (q.den n • q.num m) := by
              simp only [smul_comm_of_semigroup]
        _ = s • p.den n • p.den m • (q.den m • q.num n) := by rw [hq]
        _ = p.den m • q.den m • p.den n • s • q.num n := by
              simp only [smul_comm_of_semigroup]
    rw [h1, h2]
  mul_smul s t x := by
    induction x using ind with
    | h p =>
    simp only [smul_mk]
    apply sound
    intro m n
    dsimp only
    simp only [mul_smul_of_semigroup]
    rw [smul_comm_of_semigroup (p.den n), smul_comm_of_semigroup (p.den n), p.compat m n,
      smul_comm_of_semigroup (p.den m), smul_comm_of_semigroup (p.den m)]

/-- Canonical embedding `G →+ Boehmian G Δ`, independent of the choice of delta sequence. -/
noncomputable def embed : G →+ Boehmian G Δ where
  toFun x := mk ⟨fun n ↦ defaultDelta (G := G) (Δ := Δ) n • x,
    defaultDelta, defaultDelta_mem,
    fun m n ↦ smul_comm_of_semigroup _ _ _⟩
  map_zero' := by
    rw [← mk_zero (defaultDelta (G := G) (Δ := Δ)) defaultDelta_mem]
    apply sound
    intro m n
    simp
  map_add' x y := by
    change mk _ = mk _ + mk _
    rw [mk_add_mk]
    apply sound
    intro m n
    dsimp only
    simp only [smul_add_of_semigroup, mul_smul_of_semigroup]
    simp only [smul_comm_of_semigroup (defaultDelta n) (defaultDelta m)]

theorem embed_eq_mk (x : G) {φ : ℕ → S} (hφ : φ ∈ Δ) :
    embed x = mk ⟨fun n ↦ φ n • x, φ, hφ, fun _ _ ↦ smul_comm_of_semigroup _ _ _⟩ := by
  change mk ⟨fun n ↦ defaultDelta (G := G) (Δ := Δ) n • x,
    defaultDelta, defaultDelta_mem, _⟩ = _
  apply sound
  intro m n
  exact smul_comm_of_semigroup _ _ _

theorem embed_injective : Function.Injective (embed (G := G) (Δ := Δ)) := by
  intro x y hxy
  rw [embed_eq_mk x (defaultDelta_mem (G := G) (Δ := Δ)),
    embed_eq_mk y (defaultDelta_mem (G := G) (Δ := Δ)), eq_iff] at hxy
  apply IsDeltaFamily.cancel (G := G) (defaultDelta_mem (G := G) (Δ := Δ))
  intro k
  apply IsDeltaFamily.cancel (G := G) (defaultDelta_mem (G := G) (Δ := Δ))
  intro n
  simpa [smul_comm_of_semigroup] using hxy n k

@[simp]
theorem embed_inj {x y : G} : (embed x : Boehmian G Δ) = embed y ↔ x = y :=
  embed_injective.eq_iff

@[simp]
theorem smul_embed (s : S) (x : G) :
    (s • embed x : Boehmian G Δ) = embed (s • x) := by
  rw [embed_eq_mk x (defaultDelta_mem (G := G) (Δ := Δ)), smul_mk,
    embed_eq_mk (s • x) (defaultDelta_mem (G := G) (Δ := Δ))]
  apply sound
  intro m n
  simp [smul_comm_of_semigroup]

/-- Multiplying a Boehmian `[p.num / p.den]` by the `k`-th denominator `p.den k` produces the
embedded `k`-th numerator `embed (p.num k)`. -/
theorem den_smul_mk (p : BoehmianPair G Δ) (k : ℕ) :
    p.den k • mk p = embed (p.num k) := by
  rw [smul_mk, embed_eq_mk (p.num k) p.den_mem]
  apply sound
  intro m n
  calc
    p.den n • (p.den k • p.num m) = p.den k • (p.den n • p.num m) :=
      smul_comm_of_semigroup _ _ _
    _ = p.den k • (p.den m • p.num n) := by rw [p.compat m n]
    _ = p.den m • (p.den k • p.num n) := smul_comm_of_semigroup _ _ _
    _ = p.den m • (p.den n • p.num k) := by rw [p.compat n k]

end Core

section ScalarModule

variable {R : Type w} {G : Type u} {S : Type v}
  [Semiring R] [CommSemigroup S] [AddCommGroup G] [SMul S G] [IsSemigroupAction S G]
  [Module R G] [SMulCommClass R S G] {Δ : Set (ℕ → S)} [IsDeltaFamily G Δ]

omit [IsSemigroupAction S G] [IsDeltaFamily G Δ] in
theorem scalarPair_compat (r : R) (p : BoehmianPair G Δ) (m n : ℕ) :
    p.den n • (r • p.num m) = p.den m • (r • p.num n) := by
  rw [← smul_comm r (p.den n) (p.num m), p.compat m n, smul_comm r (p.den m) (p.num n)]

instance instSMulScalar : SMul R (Boehmian G Δ) :=
  ⟨fun r ↦ Quotient.lift
    (fun p ↦ mk ⟨fun n ↦ r • p.num n, p.den, p.den_mem, scalarPair_compat r p⟩)
    (fun p q h ↦ sound (fun m n ↦ by
      simp only
      rw [← smul_comm r (q.den n) (p.num m), h m n, smul_comm r (p.den m) (q.num n)]))⟩

@[simp]
theorem scalar_smul_mk (r : R) (p : BoehmianPair G Δ) :
    r • mk p = mk ⟨fun n ↦ r • p.num n, p.den, p.den_mem, scalarPair_compat r p⟩ := rfl

instance instModule : Module R (Boehmian G Δ) where
  smul := (· • ·)
  one_smul x := by
    induction x using ind with
    | h p =>
    change (1 : R) • mk p = mk p
    rw [scalar_smul_mk]
    apply sound
    intro m n
    simp only [one_smul]
    exact p.compat m n
  mul_smul r t x := by
    induction x using ind with
    | h p =>
    change (r * t) • mk p = r • (t • mk p)
    simp only [scalar_smul_mk]
    apply sound
    intro m n
    dsimp only
    simp only [mul_smul]
    rw [← smul_comm r (p.den n), ← smul_comm t (p.den n), p.compat m n,
      smul_comm t (p.den m), smul_comm r (p.den m)]
  smul_zero r := by
    change r • (0 : Boehmian G Δ) = 0
    rw [← mk_zero (defaultDelta (G := G) (Δ := Δ)) defaultDelta_mem, scalar_smul_mk]
    apply sound
    intro m n
    simp only [smul_zero, smul_zero_of_semigroup]
  smul_add r x y := by
    induction x, y using ind₂ with
    | h p q =>
    change r • (mk p + mk q) = r • mk p + r • mk q
    simp only [mk_add_mk, scalar_smul_mk]
    apply sound
    intro m n
    dsimp only
    simp only [smul_add_of_semigroup, smul_add, mul_smul_of_semigroup]
    have hp := p.compat m n
    have hq := q.compat m n
    have h1 : p.den n • q.den n • r • q.den m • p.num m =
        p.den m • q.den m • q.den n • r • p.num n := by
      calc
        p.den n • q.den n • r • q.den m • p.num m
            = q.den n • q.den m • r • (p.den n • p.num m) := by
              rw [smul_comm_of_semigroup (p.den n) (q.den n), ← smul_comm r (p.den n),
                smul_comm_of_semigroup (p.den n) (q.den m), ← smul_comm r (q.den m)]
        _ = q.den n • q.den m • r • (p.den m • p.num n) := by rw [hp]
        _ = p.den m • q.den m • q.den n • r • p.num n := by
              rw [smul_comm r (p.den m), smul_comm_of_semigroup (q.den m) (p.den m),
                smul_comm_of_semigroup (q.den n) (p.den m),
                smul_comm_of_semigroup (q.den n) (q.den m)]
    have h2 : p.den n • q.den n • r • p.den m • q.num m =
        p.den m • q.den m • p.den n • r • q.num n := by
      calc
        p.den n • q.den n • r • p.den m • q.num m
            = p.den n • p.den m • r • (q.den n • q.num m) := by
              rw [← smul_comm r (p.den m), ← smul_comm r (q.den n),
                smul_comm_of_semigroup (q.den n) (p.den m)]
        _ = p.den n • p.den m • r • (q.den m • q.num n) := by rw [hq]
        _ = p.den m • q.den m • p.den n • r • q.num n := by
              rw [smul_comm r (q.den m), smul_comm_of_semigroup (p.den n) (p.den m),
                smul_comm_of_semigroup (p.den n) (q.den m)]
    rw [h1, h2]
  add_smul r t x := by
    induction x using ind with
    | h p =>
    change (r + t) • mk p = r • mk p + t • mk p
    simp only [scalar_smul_mk, mk_add_mk]
    apply sound
    intro m n
    dsimp only
    simp only [add_smul, smul_add_of_semigroup, mul_smul_of_semigroup]
    rw [← smul_comm r (p.den n) (p.num m), ← smul_comm t (p.den n) (p.num m),
      p.compat m n, smul_comm r (p.den m), smul_comm t (p.den m),
      smul_comm_of_semigroup (p.den n) (p.den m),
      smul_comm_of_semigroup (p.den n) (p.den m)]
  zero_smul x := by
    induction x using ind with
    | h p =>
    change (0 : R) • mk p = 0
    rw [scalar_smul_mk, ← mk_zero (defaultDelta (G := G) (Δ := Δ)) defaultDelta_mem]
    apply sound
    intro m n
    simp only [zero_smul, smul_zero_of_semigroup]

instance instSMulCommClass : SMulCommClass R S (Boehmian G Δ) where
  smul_comm r s x := by
    induction x using ind with
    | h p =>
    simp only [smul_mk, scalar_smul_mk]
    apply sound
    intro m n
    dsimp only
    rw [smul_comm r s (p.num m), smul_comm_of_semigroup (p.den n) s,
      ← smul_comm r (p.den n) (p.num m), p.compat m n, smul_comm r (p.den m) (p.num n),
      smul_comm_of_semigroup s (p.den m)]

@[simp]
theorem embed_smul (r : R) (x : G) :
    (embed (r • x) : Boehmian G Δ) = r • embed x := by
  rw [embed_eq_mk (r • x) (defaultDelta_mem (G := G) (Δ := Δ)),
    embed_eq_mk x (defaultDelta_mem (G := G) (Δ := Δ)), scalar_smul_mk]
  apply sound
  intro m n
  dsimp only
  simp only [smul_comm, smul_comm_of_semigroup]

end ScalarModule

section AlgebraRing

variable {S : Type u} [NonUnitalCommRing S] {Δ : Set (ℕ → S)} [IsDeltaFamily S Δ]

omit [IsDeltaFamily S Δ] in
theorem mulPair_compat (p q : BoehmianPair S Δ) (m n : ℕ) :
    (p.den n * q.den n) • (p.num m * q.num m) =
      (p.den m * q.den m) • (p.num n * q.num n) := by
  change (p.den n * q.den n) * (p.num m * q.num m) =
    (p.den m * q.den m) * (p.num n * q.num n)
  have hp : p.den n * p.num m = p.den m * p.num n := p.compat m n
  have hq : q.den n * q.num m = q.den m * q.num n := q.compat m n
  calc
    (p.den n * q.den n) * (p.num m * q.num m)
        = (p.den n * p.num m) * (q.den n * q.num m) := by
          rw [mul_assoc (p.den n), mul_left_comm (q.den n) (p.num m), ← mul_assoc]
    _ = (p.den m * p.num n) * (q.den m * q.num n) := by rw [hp, hq]
    _ = (p.den m * q.den m) * (p.num n * q.num n) := by
          rw [mul_assoc (p.den m), mul_left_comm (p.num n) (q.den m), ← mul_assoc]

theorem mulPair_equiv {p₁ p₂ q₁ q₂ : BoehmianPair S Δ}
    (hp : p₁.Equiv p₂) (hq : q₁.Equiv q₂) :
    BoehmianPair.Equiv
      ⟨fun n ↦ p₁.num n * q₁.num n, fun n ↦ p₁.den n * q₁.den n,
        IsDeltaFamily.mul_mem (G := S) p₁.den_mem q₁.den_mem, mulPair_compat p₁ q₁⟩
      ⟨fun n ↦ p₂.num n * q₂.num n, fun n ↦ p₂.den n * q₂.den n,
        IsDeltaFamily.mul_mem (G := S) p₂.den_mem q₂.den_mem, mulPair_compat p₂ q₂⟩ := by
  intro m n
  change (p₂.den n * q₂.den n) * (p₁.num m * q₁.num m) =
    (p₁.den m * q₁.den m) * (p₂.num n * q₂.num n)
  have hp' : p₂.den n * p₁.num m = p₁.den m * p₂.num n := hp m n
  have hq' : q₂.den n * q₁.num m = q₁.den m * q₂.num n := hq m n
  calc
    (p₂.den n * q₂.den n) * (p₁.num m * q₁.num m)
        = (p₂.den n * p₁.num m) * (q₂.den n * q₁.num m) := by
          rw [mul_assoc (p₂.den n), mul_left_comm (q₂.den n) (p₁.num m), ← mul_assoc]
    _ = (p₁.den m * p₂.num n) * (q₁.den m * q₂.num n) := by rw [hp', hq']
    _ = (p₁.den m * q₁.den m) * (p₂.num n * q₂.num n) := by
          rw [mul_assoc (p₁.den m), mul_left_comm (p₂.num n) (q₁.den m), ← mul_assoc]

instance instMul : Mul (Boehmian S Δ) :=
  ⟨Quotient.lift₂
    (fun p q ↦ mk ⟨fun n ↦ p.num n * q.num n, fun n ↦ p.den n * q.den n,
      IsDeltaFamily.mul_mem (G := S) p.den_mem q.den_mem, mulPair_compat p q⟩)
    (fun _ _ _ _ hp hq ↦ sound (mulPair_equiv hp hq))⟩

@[simp]
theorem mk_mul_mk (p q : BoehmianPair S Δ) :
    mk p * mk q = mk ⟨fun n ↦ p.num n * q.num n, fun n ↦ p.den n * q.den n,
      IsDeltaFamily.mul_mem (G := S) p.den_mem q.den_mem, mulPair_compat p q⟩ := rfl

omit [IsDeltaFamily S Δ] in
private theorem left_distrib_pair (p q r : BoehmianPair S Δ) (m n : ℕ) :
    ((p.den n * q.den n) * (p.den n * r.den n)) *
        (p.num m * (r.den m * q.num m + q.den m * r.num m)) =
      (p.den m * (q.den m * r.den m)) *
        ((p.den n * r.den n) * (p.num n * q.num n) +
          (p.den n * q.den n) * (p.num n * r.num n)) := by
  have hp : p.den n * p.num m = p.den m * p.num n := p.compat m n
  have hq : q.den n * q.num m = q.den m * q.num n := q.compat m n
  have hr : r.den n * r.num m = r.den m * r.num n := r.compat m n
  rw [left_distrib (p.num m), left_distrib ((p.den n * q.den n) * (p.den n * r.den n)),
    left_distrib (p.den m * (q.den m * r.den m))]
  have t1 : ((p.den n * q.den n) * (p.den n * r.den n)) * (p.num m * (r.den m * q.num m)) =
      (p.den m * (q.den m * r.den m)) * ((p.den n * r.den n) * (p.num n * q.num n)) := by
    calc
      ((p.den n * q.den n) * (p.den n * r.den n)) * (p.num m * (r.den m * q.num m))
          = ((p.den n * p.num m) * (q.den n * q.num m)) * (p.den n * (r.den n * r.den m)) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = ((p.den m * p.num n) * (q.den m * q.num n)) * (p.den n * (r.den n * r.den m)) := by
            rw [hp, hq]
      _ = (p.den m * (q.den m * r.den m)) * ((p.den n * r.den n) * (p.num n * q.num n)) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
  have t2 : ((p.den n * q.den n) * (p.den n * r.den n)) * (p.num m * (q.den m * r.num m)) =
      (p.den m * (q.den m * r.den m)) * ((p.den n * q.den n) * (p.num n * r.num n)) := by
    calc
      ((p.den n * q.den n) * (p.den n * r.den n)) * (p.num m * (q.den m * r.num m))
          = ((p.den n * p.num m) * (r.den n * r.num m)) * (p.den n * (q.den n * q.den m)) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = ((p.den m * p.num n) * (r.den m * r.num n)) * (p.den n * (q.den n * q.den m)) := by
            rw [hp, hr]
      _ = (p.den m * (q.den m * r.den m)) * ((p.den n * q.den n) * (p.num n * r.num n)) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [t1, t2]

theorem mul_comm_boehmian (a b : Boehmian S Δ) : a * b = b * a := by
  induction a, b using ind₂ with
  | h u v =>
  simp only [mk_mul_mk]
  apply sound
  intro m n
  change (v.den n * u.den n) * (u.num m * v.num m) =
    (u.den m * v.den m) * (v.num n * u.num n)
  have hu : u.den n * u.num m = u.den m * u.num n := u.compat m n
  have hv : v.den n * v.num m = v.den m * v.num n := v.compat m n
  calc
    (v.den n * u.den n) * (u.num m * v.num m)
        = (u.den n * u.num m) * (v.den n * v.num m) := by
          simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = (u.den m * u.num n) * (v.den m * v.num n) := by rw [hu, hv]
    _ = (u.den m * v.den m) * (v.num n * u.num n) := by
          simp only [mul_assoc, mul_left_comm, mul_comm]

noncomputable instance instNonUnitalCommRing : NonUnitalCommRing (Boehmian S Δ) where
  toAddCommGroup := instAddCommGroup
  mul := (· * ·)
  left_distrib x y z := by
    induction x using ind with
    | h p =>
    induction y using ind with
    | h q =>
    induction z using ind with
    | h r =>
    simp only [mk_add_mk, mk_mul_mk]
    apply sound
    intro m n
    exact left_distrib_pair p q r m n
  right_distrib x y z := by
    rw [mul_comm_boehmian (x + y) z, mul_comm_boehmian x z, mul_comm_boehmian y z]
    induction x using ind with
    | h p =>
    induction y using ind with
    | h q =>
    induction z using ind with
    | h r =>
    simp only [mk_add_mk, mk_mul_mk]
    apply sound
    intro m n
    exact left_distrib_pair r p q m n
  zero_mul x := by
    induction x using ind with
    | h p =>
    rw [← mk_zero (defaultDelta (G := S) (Δ := Δ)) defaultDelta_mem, mk_mul_mk]
    apply sound
    intro m n
    simp
  mul_zero x := by
    induction x using ind with
    | h p =>
    rw [← mk_zero (defaultDelta (G := S) (Δ := Δ)) defaultDelta_mem, mk_mul_mk]
    apply sound
    intro m n
    simp
  mul_assoc x y z := by
    induction x using ind with
    | h p =>
    induction y using ind with
    | h q =>
    induction z using ind with
    | h r =>
    simp only [mk_mul_mk]
    apply sound
    intro m n
    change (p.den n * (q.den n * r.den n)) * ((p.num m * q.num m) * r.num m) =
      ((p.den m * q.den m) * r.den m) * (p.num n * (q.num n * r.num n))
    have hp : p.den n * p.num m = p.den m * p.num n := p.compat m n
    have hq : q.den n * q.num m = q.den m * q.num n := q.compat m n
    have hr : r.den n * r.num m = r.den m * r.num n := r.compat m n
    calc
      (p.den n * (q.den n * r.den n)) * ((p.num m * q.num m) * r.num m)
          = (p.den n * p.num m) * (q.den n * q.num m) * (r.den n * r.num m) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = (p.den m * p.num n) * (q.den m * q.num n) * (r.den m * r.num n) := by rw [hp, hq, hr]
      _ = ((p.den m * q.den m) * r.den m) * (p.num n * (q.num n * r.num n)) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
  mul_comm := mul_comm_boehmian

@[simp]
theorem embed_mul (x y : S) :
    (embed (x * y) : Boehmian S Δ) = embed x * embed y := by
  rw [embed_eq_mk x (defaultDelta_mem (G := S) (Δ := Δ)),
    embed_eq_mk y (defaultDelta_mem (G := S) (Δ := Δ)),
    embed_eq_mk (x * y) (IsDeltaFamily.mul_mem (G := S)
      (defaultDelta_mem (G := S) (Δ := Δ)) (defaultDelta_mem (G := S) (Δ := Δ))),
    mk_mul_mk]
  apply sound
  intro m n
  change (defaultDelta (G := S) (Δ := Δ) n * defaultDelta (G := S) (Δ := Δ) n) *
      ((defaultDelta (G := S) (Δ := Δ) m * defaultDelta (G := S) (Δ := Δ) m) * (x * y)) =
    (defaultDelta (G := S) (Δ := Δ) m * defaultDelta (G := S) (Δ := Δ) m) *
      ((defaultDelta (G := S) (Δ := Δ) n * x) * (defaultDelta (G := S) (Δ := Δ) n * y))
  simp only [mul_assoc, mul_left_comm, mul_comm]

theorem smul_eq_embed_mul (s : S) (x : Boehmian S Δ) :
    s • x = embed s * x := by
  induction x using ind with
  | h p =>
  rw [embed_eq_mk s (defaultDelta_mem (G := S) (Δ := Δ)), smul_mk, mk_mul_mk]
  apply sound
  intro m n
  change (defaultDelta (G := S) (Δ := Δ) n * p.den n) * (s * p.num m) =
    p.den m * ((defaultDelta n * s) * p.num n)
  have hp : p.den n * p.num m = p.den m * p.num n := p.compat m n
  calc
    (defaultDelta (G := S) (Δ := Δ) n * p.den n) * (s * p.num m)
        = (defaultDelta n * s) * (p.den n * p.num m) := by
          rw [mul_assoc (defaultDelta n), mul_left_comm (p.den n) s, ← mul_assoc]
    _ = (defaultDelta n * s) * (p.den m * p.num n) := by rw [hp]
    _ = p.den m * ((defaultDelta n * s) * p.num n) := by
          rw [mul_left_comm (defaultDelta n * s) (p.den m) (p.num n)]

end AlgebraRing

section Convergence

open Filter
open scoped Topology

variable {G : Type u} {S : Type v} [CommSemigroup S] [AddCommGroup G] [SMul S G]
  [IsSemigroupAction S G] [TopologicalSpace G] {Δ : Set (ℕ → S)} [IsDeltaFamily G Δ]

/-- $\delta$-convergence in a Boehmian space `Boehmian G Δ`: there exists a delta sequence
`φ ∈ Δ` such that for each `k`, `φ k • F n` and `φ k • L` are embedded elements of `G`
converging in `G` as `n → ∞`. -/
@[expose] def IsDeltaConvergent (F : ℕ → Boehmian G Δ) (L : Boehmian G Δ) : Prop :=
  ∃ (φ : ℕ → S) (_ : φ ∈ Δ) (x : ℕ → ℕ → G) (y : ℕ → G),
    (∀ n k : ℕ, φ k • F n = embed (x n k)) ∧
    (∀ k : ℕ, φ k • L = embed (y k)) ∧
    ∀ k : ℕ, Tendsto (fun n ↦ x n k) atTop (𝓝 (y k))

theorem isDeltaConvergent_def (F : ℕ → Boehmian G Δ) (L : Boehmian G Δ) :
    IsDeltaConvergent F L =
      ∃ (φ : ℕ → S) (_ : φ ∈ Δ) (x : ℕ → ℕ → G) (y : ℕ → G),
        (∀ n k : ℕ, φ k • F n = embed (x n k)) ∧
        (∀ k : ℕ, φ k • L = embed (y k)) ∧
        ∀ k : ℕ, Tendsto (fun n ↦ x n k) atTop (𝓝 (y k)) := rfl

theorem isDeltaConvergent_iff (F : ℕ → Boehmian G Δ) (L : Boehmian G Δ) :
    IsDeltaConvergent F L ↔
      ∃ (φ : ℕ → S) (_ : φ ∈ Δ) (x : ℕ → ℕ → G) (y : ℕ → G),
        (∀ n k : ℕ, φ k • F n = embed (x n k)) ∧
        (∀ k : ℕ, φ k • L = embed (y k)) ∧
        ∀ k : ℕ, Tendsto (fun n ↦ x n k) atTop (𝓝 (y k)) := Iff.rfl

/-- $\Delta$-convergence in a Boehmian space `Boehmian G Δ`: there exists a delta sequence
`φ ∈ Δ` such that `(F n - L)` multiplied by `φ n` lies in `G` for each `n` and converges to `0`
in `G` as `n → ∞`. -/
@[expose] def IsCapDeltaConvergent (F : ℕ → Boehmian G Δ) (L : Boehmian G Δ) : Prop :=
  ∃ (φ : ℕ → S) (_ : φ ∈ Δ) (x : ℕ → G),
    (∀ n : ℕ, φ n • (F n - L) = embed (x n)) ∧ Tendsto x atTop (𝓝 0)

theorem isCapDeltaConvergent_def (F : ℕ → Boehmian G Δ) (L : Boehmian G Δ) :
    IsCapDeltaConvergent F L =
      ∃ (φ : ℕ → S) (_ : φ ∈ Δ) (x : ℕ → G),
        (∀ n : ℕ, φ n • (F n - L) = embed (x n)) ∧ Tendsto x atTop (𝓝 0) := rfl

theorem isCapDeltaConvergent_iff (F : ℕ → Boehmian G Δ) (L : Boehmian G Δ) :
    IsCapDeltaConvergent F L ↔
      ∃ (φ : ℕ → S) (_ : φ ∈ Δ) (x : ℕ → G),
        (∀ n : ℕ, φ n • (F n - L) = embed (x n)) ∧ Tendsto x atTop (𝓝 0) := Iff.rfl

/-- Embedded convergent sequences in `G` are $\delta$-convergent in `Boehmian G Δ` whenever
the action of each `s : S` is continuous on `G`. -/
theorem isDeltaConvergent_embed {f : ℕ → G} {l : G} (hf : Tendsto f atTop (𝓝 l))
    (hcont : ∀ s : S, Continuous (fun x : G ↦ s • x)) :
    IsDeltaConvergent (fun n ↦ embed (f n)) (embed l : Boehmian G Δ) := by
  obtain ⟨φ, hφ⟩ := IsDeltaFamily.nonempty (G := G) (Δ := Δ)
  refine ⟨φ, hφ, fun n k ↦ φ k • f n, fun k ↦ φ k • l, ?_, ?_, ?_⟩
  · intro n k; exact smul_embed (G := G) (Δ := Δ) (φ k) (f n)
  · intro k; exact smul_embed (G := G) (Δ := Δ) (φ k) l
  · intro k
    exact ((hcont (φ k)).continuousAt.tendsto).comp hf

/-- Embedded sequences in `G` satisfying `φ n • (f n - l) → 0` are $\Delta$-convergent in
`Boehmian G Δ`. -/
theorem isCapDeltaConvergent_embed_of_tendsto {f : ℕ → G} {l : G} {φ : ℕ → S} (hφ : φ ∈ Δ)
    (htend : Tendsto (fun n ↦ φ n • (f n - l)) atTop (𝓝 0)) :
    IsCapDeltaConvergent (fun n ↦ embed (f n)) (embed l : Boehmian G Δ) := by
  refine ⟨φ, hφ, fun n ↦ φ n • (f n - l), fun n ↦ ?_, htend⟩
  rw [← map_sub, smul_embed (G := G) (Δ := Δ)]

/-- $\delta$-limits are unique in `Boehmian G Δ` when `G` is `T2Space` and every `s : S` acts
continuously on `G`. -/
theorem isDeltaConvergent_unique [T2Space G]
    (hcont : ∀ s : S, Continuous (fun x : G ↦ s • x))
    {F : ℕ → Boehmian G Δ} {L₁ L₂ : Boehmian G Δ}
    (h₁ : IsDeltaConvergent F L₁) (h₂ : IsDeltaConvergent F L₂) : L₁ = L₂ := by
  rcases h₁ with ⟨φ, hφ, x₁, y₁, hx₁, hy₁, ht₁⟩
  rcases h₂ with ⟨ψ, hψ, x₂, y₂, hx₂, hy₂, ht₂⟩
  have hprod : ∀ k m : ℕ, ψ m • y₁ k = φ k • y₂ m := by
    intro k m
    have hlim₁ : Tendsto (fun n ↦ ψ m • x₁ n k) atTop (𝓝 (ψ m • y₁ k)) :=
      ((hcont (ψ m)).continuousAt.tendsto).comp (ht₁ k)
    have hlim₂ : Tendsto (fun n ↦ φ k • x₂ n m) atTop (𝓝 (φ k • y₂ m)) :=
      ((hcont (φ k)).continuousAt.tendsto).comp (ht₂ m)
    have heq : (fun n ↦ ψ m • x₁ n k) = (fun n ↦ φ k • x₂ n m) := by
      funext n
      apply embed_injective (G := G) (Δ := Δ)
      rw [← smul_embed, ← hx₁ n k, ← smul_embed, ← hx₂ n m, smul_comm_of_semigroup]
    rw [heq] at hlim₁
    exact tendsto_nhds_unique hlim₁ hlim₂
  have compat₁ : ∀ m n : ℕ, φ n • y₁ m = φ m • y₁ n := by
    intro m n
    apply embed_injective (G := G) (Δ := Δ)
    rw [← smul_embed, ← hy₁ m, ← smul_embed, ← hy₁ n, smul_comm_of_semigroup]
  have compat₂ : ∀ m n : ℕ, ψ n • y₂ m = ψ m • y₂ n := by
    intro m n
    apply embed_injective (G := G) (Δ := Δ)
    rw [← smul_embed, ← hy₂ m, ← smul_embed, ← hy₂ n, smul_comm_of_semigroup]
  let p₁ : BoehmianPair G Δ := ⟨y₁, φ, hφ, compat₁⟩
  let p₂ : BoehmianPair G Δ := ⟨y₂, ψ, hψ, compat₂⟩
  have hp₁ : L₁ = mk p₁ := by
    induction L₁ using ind with
    | h q =>
      apply sound
      intro m n
      apply embed_injective (G := G) (Δ := Δ)
      calc
        embed (φ n • q.num m) = φ n • embed (q.num m) := (smul_embed _ _).symm
        _ = φ n • (q.den m • mk q) := by rw [den_smul_mk]
        _ = q.den m • (φ n • mk q) := smul_comm_of_semigroup _ _ _
        _ = q.den m • embed (y₁ n) := by rw [hy₁ n]
        _ = embed (q.den m • y₁ n) := smul_embed _ _
  have hp₂ : L₂ = mk p₂ := by
    induction L₂ using ind with
    | h q =>
      apply sound
      intro m n
      apply embed_injective (G := G) (Δ := Δ)
      calc
        embed (ψ n • q.num m) = ψ n • embed (q.num m) := (smul_embed _ _).symm
        _ = ψ n • (q.den m • mk q) := by rw [den_smul_mk]
        _ = q.den m • (ψ n • mk q) := smul_comm_of_semigroup _ _ _
        _ = q.den m • embed (y₂ n) := by rw [hy₂ n]
        _ = embed (q.den m • y₂ n) := smul_embed _ _
  rw [hp₁, hp₂]
  exact sound (fun m n ↦ hprod m n)

end Convergence

section FunctorialMap

open Filter
open scoped Topology

variable {G₁ : Type u} {S₁ : Type v} [CommSemigroup S₁] [AddCommGroup G₁] [SMul S₁ G₁]
  [IsSemigroupAction S₁ G₁] {Δ₁ : Set (ℕ → S₁)} [IsDeltaFamily G₁ Δ₁]
  {G₂ : Type*} {S₂ : Type*} [CommSemigroup S₂] [AddCommGroup G₂] [SMul S₂ G₂]
  [IsSemigroupAction S₂ G₂] {Δ₂ : Set (ℕ → S₂)} [IsDeltaFamily G₂ Δ₂]

/-- Functorial lift of a compatible pair `(Φ : G₁ →+ G₂, Ψ : S₁ →ₙ* S₂)` sending `Δ₁` into
`Δ₂` to an additive group homomorphism `Boehmian G₁ Δ₁ →+ Boehmian G₂ Δ₂`. -/
@[expose] def map (Φ : G₁ →+ G₂) (Ψ : S₁ →ₙ* S₂)
    (hcompat : ∀ (s : S₁) (x : G₁), Φ (s • x) = Ψ s • Φ x)
    (hΔ : ∀ {φ : ℕ → S₁}, φ ∈ Δ₁ → (fun n ↦ Ψ (φ n)) ∈ Δ₂) :
    Boehmian G₁ Δ₁ →+ Boehmian G₂ Δ₂ where
  toFun := Quotient.lift
    (fun p ↦ mk ⟨fun n ↦ Φ (p.num n), fun n ↦ Ψ (p.den n), hΔ p.den_mem,
      fun m n ↦ by rw [← hcompat, p.compat m n, hcompat]⟩)
    (fun p q h ↦ sound (fun m n ↦ by
      simp only
      rw [← hcompat, h m n, hcompat]))
  map_zero' := by
    rw [← mk_zero (defaultDelta (G := G₁) (Δ := Δ₁)) defaultDelta_mem]
    change mk _ = 0
    simp only [map_zero]
    exact mk_zero _ _
  map_add' x y := by
    induction x, y using ind₂ with
    | h p q =>
    rw [mk_add_mk]
    change mk _ = mk _ + mk _
    rw [mk_add_mk]
    apply sound
    intro m n
    simp only [map_add, hcompat, map_mul]
    rw [smul_add_of_semigroup, smul_add_of_semigroup]
    have hp := p.compat m n
    have hq := q.compat m n
    have h1 : (Ψ (p.den n) * Ψ (q.den n)) • (Ψ (q.den m) • Φ (p.num m)) =
        (Ψ (p.den m) * Ψ (q.den m)) • (Ψ (q.den n) • Φ (p.num n)) := by
      calc
        (Ψ (p.den n) * Ψ (q.den n)) • (Ψ (q.den m) • Φ (p.num m))
            = Ψ (q.den n) • (Ψ (q.den m) • Φ (p.den n • p.num m)) := by
              rw [mul_smul_of_semigroup, smul_comm_of_semigroup (Ψ (p.den n)),
                smul_comm_of_semigroup (Ψ (p.den n)), hcompat]
        _ = (Ψ (p.den m) * Ψ (q.den m)) • (Ψ (q.den n) • Φ (p.num n)) := by
              rw [hp, hcompat, mul_smul_of_semigroup, smul_comm_of_semigroup (Ψ (q.den n)),
                smul_comm_of_semigroup (Ψ (p.den m)), smul_comm_of_semigroup (Ψ (p.den m))]
    have h2 : (Ψ (p.den n) * Ψ (q.den n)) • (Ψ (p.den m) • Φ (q.num m)) =
        (Ψ (p.den m) * Ψ (q.den m)) • (Ψ (p.den n) • Φ (q.num n)) := by
      calc
        (Ψ (p.den n) * Ψ (q.den n)) • (Ψ (p.den m) • Φ (q.num m))
            = Ψ (p.den n) • (Ψ (p.den m) • Φ (q.den n • q.num m)) := by
              rw [mul_smul_of_semigroup, smul_comm_of_semigroup (Ψ (q.den n)) (Ψ (p.den m)),
                hcompat]
        _ = (Ψ (p.den m) * Ψ (q.den m)) • (Ψ (p.den n) • Φ (q.num n)) := by
              rw [hq, hcompat, mul_smul_of_semigroup,
                smul_comm_of_semigroup (Ψ (p.den n)) (Ψ (p.den m)),
                smul_comm_of_semigroup (Ψ (p.den n)) (Ψ (q.den m))]
    rw [h1, h2]

@[simp]
theorem map_mk (Φ : G₁ →+ G₂) (Ψ : S₁ →ₙ* S₂)
    (hcompat : ∀ (s : S₁) (x : G₁), Φ (s • x) = Ψ s • Φ x)
    (hΔ : ∀ {φ : ℕ → S₁}, φ ∈ Δ₁ → (fun n ↦ Ψ (φ n)) ∈ Δ₂)
    (p : BoehmianPair G₁ Δ₁) :
    map Φ Ψ hcompat hΔ (mk p) =
      mk ⟨fun n ↦ Φ (p.num n), fun n ↦ Ψ (p.den n), hΔ p.den_mem,
        fun m n ↦ by rw [← hcompat, p.compat m n, hcompat]⟩ := rfl

@[simp]
theorem map_embed (Φ : G₁ →+ G₂) (Ψ : S₁ →ₙ* S₂)
    (hcompat : ∀ (s : S₁) (x : G₁), Φ (s • x) = Ψ s • Φ x)
    (hΔ : ∀ {φ : ℕ → S₁}, φ ∈ Δ₁ → (fun n ↦ Ψ (φ n)) ∈ Δ₂)
    (x : G₁) :
    map Φ Ψ hcompat hΔ (embed x) = embed (Φ x) := by
  rw [embed_eq_mk x (defaultDelta_mem (G := G₁) (Δ := Δ₁)), map_mk,
    embed_eq_mk (Φ x) (hΔ (defaultDelta_mem (G := G₁) (Δ := Δ₁)))]
  apply sound
  intro m n
  simp [hcompat, smul_comm_of_semigroup]

@[simp]
theorem map_action (Φ : G₁ →+ G₂) (Ψ : S₁ →ₙ* S₂)
    (hcompat : ∀ (s : S₁) (x : G₁), Φ (s • x) = Ψ s • Φ x)
    (hΔ : ∀ {φ : ℕ → S₁}, φ ∈ Δ₁ → (fun n ↦ Ψ (φ n)) ∈ Δ₂)
    (s : S₁) (F : Boehmian G₁ Δ₁) :
    map Φ Ψ hcompat hΔ (s • F) = Ψ s • map Φ Ψ hcompat hΔ F := by
  induction F using ind with
  | h p =>
  rw [smul_mk, map_mk, map_mk, smul_mk]
  apply sound
  intro m n
  dsimp only
  rw [hcompat, smul_comm_of_semigroup (Ψ (p.den n)), ← hcompat, p.compat m n, hcompat,
    smul_comm_of_semigroup (Ψ s)]

theorem map_smul {R : Type*} [Semiring R] [Module R G₁] [Module R G₂]
    [SMulCommClass R S₁ G₁] [SMulCommClass R S₂ G₂]
    (Φ : G₁ →+ G₂) (hΦ_smul : ∀ (r : R) (x : G₁), Φ (r • x) = r • Φ x) (Ψ : S₁ →ₙ* S₂)
    (hcompat : ∀ (s : S₁) (x : G₁), Φ (s • x) = Ψ s • Φ x)
    (hΔ : ∀ {φ : ℕ → S₁}, φ ∈ Δ₁ → (fun n ↦ Ψ (φ n)) ∈ Δ₂)
    (r : R) (F : Boehmian G₁ Δ₁) :
    map Φ Ψ hcompat hΔ (r • F) = r • map Φ Ψ hcompat hΔ F := by
  induction F using ind with
  | h p =>
  rw [scalar_smul_mk, map_mk, map_mk, scalar_smul_mk]
  apply sound
  intro m n
  dsimp only
  rw [hΦ_smul, ← smul_comm r, ← hcompat, p.compat m n, hcompat, smul_comm r]

theorem map_injective (Φ : G₁ →+ G₂) (hΦ : Function.Injective Φ) (Ψ : S₁ →ₙ* S₂)
    (hcompat : ∀ (s : S₁) (x : G₁), Φ (s • x) = Ψ s • Φ x)
    (hΔ : ∀ {φ : ℕ → S₁}, φ ∈ Δ₁ → (fun n ↦ Ψ (φ n)) ∈ Δ₂) :
    Function.Injective (map Φ Ψ hcompat hΔ) := by
  intro x y hxy
  induction x, y using ind₂ with
  | h p q =>
  rw [map_mk, map_mk, eq_iff] at hxy
  apply sound
  intro m n
  apply hΦ
  rw [hcompat, hcompat]
  exact hxy m n

theorem map_isDeltaConvergent [TopologicalSpace G₁] [TopologicalSpace G₂]
    (Φ : G₁ →+ G₂) (hΦ : Continuous Φ) (Ψ : S₁ →ₙ* S₂)
    (hcompat : ∀ (s : S₁) (x : G₁), Φ (s • x) = Ψ s • Φ x)
    (hΔ : ∀ {φ : ℕ → S₁}, φ ∈ Δ₁ → (fun n ↦ Ψ (φ n)) ∈ Δ₂)
    {F : ℕ → Boehmian G₁ Δ₁} {L : Boehmian G₁ Δ₁}
    (hconv : IsDeltaConvergent F L) :
    IsDeltaConvergent (fun n ↦ map Φ Ψ hcompat hΔ (F n)) (map Φ Ψ hcompat hΔ L) := by
  rcases hconv with ⟨φ, hφ, x, y, hx, hy, ht⟩
  refine ⟨fun k ↦ Ψ (φ k), hΔ hφ, fun n k ↦ Φ (x n k), fun k ↦ Φ (y k), ?_, ?_, ?_⟩
  · intro n k
    rw [← map_action, hx n k, map_embed]
  · intro k
    rw [← map_action, hy k, map_embed]
  · intro k
    exact (hΦ.continuousAt.tendsto).comp (ht k)

theorem map_isCapDeltaConvergent [TopologicalSpace G₁] [TopologicalSpace G₂]
    (Φ : G₁ →+ G₂) (hΦ : Continuous Φ) (Ψ : S₁ →ₙ* S₂)
    (hcompat : ∀ (s : S₁) (x : G₁), Φ (s • x) = Ψ s • Φ x)
    (hΔ : ∀ {φ : ℕ → S₁}, φ ∈ Δ₁ → (fun n ↦ Ψ (φ n)) ∈ Δ₂)
    {F : ℕ → Boehmian G₁ Δ₁} {L : Boehmian G₁ Δ₁}
    (hconv : IsCapDeltaConvergent F L) :
    IsCapDeltaConvergent (fun n ↦ map Φ Ψ hcompat hΔ (F n)) (map Φ Ψ hcompat hΔ L) := by
  rcases hconv with ⟨φ, hφ, x, hx, ht⟩
  refine ⟨fun n ↦ Ψ (φ n), hΔ hφ, fun n ↦ Φ (x n), ?_, ?_⟩
  · intro n
    rw [← map_sub, ← map_action, hx n, map_embed]
  · have hcomp : Tendsto (fun n ↦ Φ (x n)) atTop (𝓝 (Φ 0)) :=
      (hΦ.continuousAt.tendsto).comp ht
    simpa only [map_zero] using hcomp

end FunctorialMap

end Boehmian

end

end HarmonicAnalysis
