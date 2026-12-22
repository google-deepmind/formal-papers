module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Prod

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heinrich's Quantum Query Model for Numerical Problems

This module formalizes Heinrich's quantum query model for information-based complexity: the
$m$-qubit Hilbert space `QuantumQuery.QubitHilbert`, the register-splitting bijection
`QuantumQuery.registerEquiv`, bundled quantum queries `QuantumQuery` with their unitary oracle
operators `QuantumQuery.unitary` and modular-negation inversion `QuantumQuery.negXRegisterUnitary`,
single-measurement quantum algorithms `QuantumQuery.QuantumAlgorithm`, their output probability
distributions `QuantumQuery.QuantumAlgorithm.prob`, and the $n$-th minimal worst-case quantum query
error `QuantumQuery.minQueryError` and `QuantumQuery.minQueryErrorStd` valued in
$\mathbb{R}_{\ge 0}^\infty$.

## Main declarations

- `QuantumQuery.QubitHilbert`: $2^m$-dimensional complex Hilbert space of an $m$-qubit system.
- `QuantumQuery.registerEquiv`: explicit register-splitting bijection
  $\mathrm{Fin}(2^m) \simeq \mathrm{Fin}(2^{m'}) \times \mathrm{Fin}(2^{m''}) \times
  \mathrm{Fin}(2^{m - m' - m''})$ for $m' + m'' \le m$.
- `QuantumQuery`: bundled quantum query $(m, m', m'', Z, \tau, \beta)$ with permutation
  `QuantumQuery.queryPerm` and unitary operator `QuantumQuery.unitary`.
- `QuantumQuery.negXRegisterUnitary`, `QuantumQuery.negXRegisterUnitary_conj_unitary`:
  modular negation on the output register conjugates $Q_f$ to $Q_f^{-1}$.
- `QuantumQuery.QuantumAlgorithm`: single-measurement quantum algorithm
  $(Q, (U_j)_{j=0}^n, b, \varphi)$ with evaluation operator `evalOp`, normalized final state
  `finalState`, output probability `prob`, and postprocessing `mapOutput`.
- `QuantumQuery.QuantumAlgorithm.funError`, `QuantumQuery.QuantumAlgorithm.algError`,
  `QuantumQuery.minQueryError`, `QuantumQuery.minQueryErrorStd`: individual, worst-case, and
  minimal $n$-query errors in $\mathbb{R}_{\ge 0}^\infty$, together with monotonicity,
  constant/bounded 0-query bounds, positive scaling (`minQueryError_smul`), and perturbation
  stability (`minQueryError_perturbation`).
- `QuantumQuery.boolEval_oneQuery_error_eq_zero`,
  `QuantumQuery.boolEval_zeroQuery_error_ge_half`: nontrivial 1-query upper bound and 0-query
  lower bound witnesses on `Bool → Bool`.

## References

* Bernd Käßemodel, Tino Ullrich, *Quantum integration in Besov spaces with mixed smoothness*,
  arXiv:2610.17204 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal

/-- A quantum query $Q = (m, m', m'', Z, \tau, \beta)$ on functions $D \to R$ in Heinrich's
information-based complexity model. -/
structure QuantumQuery (D R : Type*) where
  /-- Total number of qubits $m$ of the query register space. -/
  m : ℕ
  /-- Number of qubits $m'$ of the query index register. -/
  m' : ℕ
  /-- Number of qubits $m''$ of the query output register. -/
  m'' : ℕ
  /-- Register-size constraint $m' + m'' \le m$. -/
  hm : m' + m'' ≤ m
  /-- Nonempty subset $Z \subseteq \{0, \dots, 2^{m'}-1\}$ of active query indices. -/
  Z : Set (Fin (2 ^ m'))
  /-- Nonemptiness witness for the active query index set $Z$. -/
  hZ : Z.Nonempty
  /-- Sampling map $\tau : Z \to D$ assigning domain points to active query indices. -/
  τ : Z → D
  /-- Value-encoding map $\beta : R \to \{0, \dots, 2^{m''}-1\}$. -/
  β : R → Fin (2 ^ m'')

namespace QuantumQuery

/-! ### Qubit Hilbert space and modular register arithmetic -/

/-- The $2^m$-dimensional complex Hilbert space $H_m = \mathbb{C}^{2^m}$ of an $m$-qubit system,
equipped with the computational basis `EuclideanSpace.single i 1`. -/
abbrev QubitHilbert (m : ℕ) := EuclideanSpace ℂ (Fin (2 ^ m))

/-- Addition modulo $2^k$ on `Fin (2 ^ k)`. -/
def addMod {k : ℕ} (x y : Fin (2 ^ k)) : Fin (2 ^ k) :=
  ⟨(x.val + y.val) % 2 ^ k, Nat.mod_lt _ (by positivity)⟩

/-- Subtraction modulo $2^k$ on `Fin (2 ^ k)`. -/
def subMod {k : ℕ} (x y : Fin (2 ^ k)) : Fin (2 ^ k) :=
  ⟨(x.val + (2 ^ k - y.val)) % 2 ^ k, Nat.mod_lt _ (by positivity)⟩

/-- Negation modulo $2^k$ on `Fin (2 ^ k)`. -/
def negMod {k : ℕ} (x : Fin (2 ^ k)) : Fin (2 ^ k) :=
  ⟨(2 ^ k - x.val) % 2 ^ k, Nat.mod_lt _ (by positivity)⟩

theorem addMod_def {k : ℕ} (x y : Fin (2 ^ k)) :
    addMod x y = ⟨(x.val + y.val) % 2 ^ k, Nat.mod_lt _ (by positivity)⟩ :=
  rfl

theorem subMod_def {k : ℕ} (x y : Fin (2 ^ k)) :
    subMod x y = ⟨(x.val + (2 ^ k - y.val)) % 2 ^ k, Nat.mod_lt _ (by positivity)⟩ :=
  rfl

theorem negMod_def {k : ℕ} (x : Fin (2 ^ k)) :
    negMod x = ⟨(2 ^ k - x.val) % 2 ^ k, Nat.mod_lt _ (by positivity)⟩ :=
  rfl

@[simp]
theorem val_addMod {k : ℕ} (x y : Fin (2 ^ k)) :
    (addMod x y).val = (x.val + y.val) % 2 ^ k :=
  rfl

@[simp]
theorem val_subMod {k : ℕ} (x y : Fin (2 ^ k)) :
    (subMod x y).val = (x.val + (2 ^ k - y.val)) % 2 ^ k :=
  rfl

@[simp]
theorem val_negMod {k : ℕ} (x : Fin (2 ^ k)) :
    (negMod x).val = (2 ^ k - x.val) % 2 ^ k :=
  rfl

private lemma negMod_val_cases {N a : ℕ} (ha : a < N) :
    (N - a) % N = if a = 0 then 0 else N - a := by
  split_ifs with h
  · subst h
    simp
  · exact Nat.mod_eq_of_lt (by omega)

theorem addMod_zero_left {k : ℕ} (x : Fin (2 ^ k)) :
    addMod ⟨0, by positivity⟩ x = x := by
  ext
  simp [Nat.mod_eq_of_lt x.isLt]

theorem addMod_zero_right {k : ℕ} (x : Fin (2 ^ k)) :
    addMod x ⟨0, by positivity⟩ = x := by
  ext
  simp [Nat.mod_eq_of_lt x.isLt]

@[simp]
theorem subMod_self {k : ℕ} (x : Fin (2 ^ k)) :
    subMod x x = ⟨0, by positivity⟩ := by
  ext
  have hx := x.isLt
  have hsum : x.val + (2 ^ k - x.val) = 2 ^ k := by omega
  simp [hsum]

@[simp]
theorem subMod_addMod {k : ℕ} (x y : Fin (2 ^ k)) :
    subMod (addMod x y) y = x := by
  ext
  have hx := x.isLt
  have hy := y.isLt
  simp only [val_subMod, val_addMod]
  rw [Nat.mod_add_mod]
  have hsum : x.val + y.val + (2 ^ k - y.val) = x.val + 2 ^ k := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

@[simp]
theorem addMod_subMod {k : ℕ} (x y : Fin (2 ^ k)) :
    addMod (subMod x y) y = x := by
  ext
  have hx := x.isLt
  have hy := y.isLt
  simp only [val_addMod, val_subMod]
  rw [Nat.mod_add_mod]
  have hsum : x.val + (2 ^ k - y.val) + y.val = x.val + 2 ^ k := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

@[simp]
theorem negMod_negMod {k : ℕ} (x : Fin (2 ^ k)) :
    negMod (negMod x) = x := by
  ext
  have hx := x.isLt
  simp only [val_negMod]
  rw [negMod_val_cases hx]
  split_ifs with h
  · simp [h]
  · rw [negMod_val_cases (by omega)]
    split_ifs <;> omega

@[simp]
theorem negMod_addMod_negMod {k : ℕ} (x y : Fin (2 ^ k)) :
    negMod (addMod (negMod x) y) = subMod x y := by
  ext
  have hx := x.isLt
  have hy := y.isLt
  simp only [val_negMod, val_addMod, val_subMod]
  rcases Nat.eq_zero_or_pos x.val with hx0 | hxpos
  · simp [hx0, Nat.mod_eq_of_lt hy]
  · rw [negMod_val_cases hx]
    simp only [Nat.ne_of_gt hxpos, ↓reduceIte]
    rcases Nat.eq_zero_or_pos y.val with hy0 | hypos
    · have h1 : (2 ^ k - x.val) % 2 ^ k = 2 ^ k - x.val := Nat.mod_eq_of_lt (by omega)
      have h2 : (2 ^ k - (2 ^ k - x.val)) % 2 ^ k = x.val := by
        rw [show 2 ^ k - (2 ^ k - x.val) = x.val by omega, Nat.mod_eq_of_lt hx]
      simp [hy0, h1, h2, Nat.mod_eq_of_lt hx]
    · rcases lt_trichotomy x.val y.val with hxy | hxy | hyx
      · have hsplit : 2 ^ k - x.val + y.val = (y.val - x.val) + 2 ^ k := by omega
        have hlt1 : y.val - x.val < 2 ^ k := by omega
        have hlt2 : 2 ^ k - (y.val - x.val) < 2 ^ k := by omega
        have hlt3 : x.val + (2 ^ k - y.val) < 2 ^ k := by omega
        rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2,
          Nat.mod_eq_of_lt hlt3]
        omega
      · have hsum1 : 2 ^ k - x.val + y.val = 2 ^ k := by omega
        have hsum2 : x.val + (2 ^ k - y.val) = 2 ^ k := by omega
        rw [hsum1, Nat.mod_self, Nat.sub_zero, Nat.mod_self, hsum2, Nat.mod_self]
      · have hlt1 : 2 ^ k - x.val + y.val < 2 ^ k := by omega
        have hlt2 : 2 ^ k - (2 ^ k - x.val + y.val) < 2 ^ k := by omega
        have hsplit : x.val + (2 ^ k - y.val) = (x.val - y.val) + 2 ^ k := by omega
        have hlt3 : x.val - y.val < 2 ^ k := by omega
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, hsplit, Nat.add_mod_right,
          Nat.mod_eq_of_lt hlt3]
        omega

/-! ### Register-splitting bijection -/

/-- Explicit bijection splitting an $m$-qubit computational basis index into an $m'$-qubit input
register, an $m''$-qubit output register, and an $(m - m' - m'')$-qubit auxiliary register. -/
def registerEquiv {m m' m'' : ℕ} (hm : m' + m'' ≤ m) :
    Fin (2 ^ m) ≃ Fin (2 ^ m') × Fin (2 ^ m'') × Fin (2 ^ (m - m' - m'')) :=
  ((finCongr (by rw [← pow_add, ← pow_add]; congr 1; omega)).trans finProdFinEquiv.symm).trans
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

theorem registerEquiv_def {m m' m'' : ℕ} (hm : m' + m'' ≤ m) :
    registerEquiv hm =
      ((finCongr (by rw [← pow_add, ← pow_add]; congr 1; omega)).trans finProdFinEquiv.symm).trans
        (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm) :=
  rfl

@[simp]
theorem val_registerEquiv_symm {m m' m'' : ℕ} (hm : m' + m'' ≤ m)
    (i : Fin (2 ^ m')) (x : Fin (2 ^ m'')) (y : Fin (2 ^ (m - m' - m''))) :
    ((registerEquiv hm).symm (i, x, y)).val =
      (2 ^ m'' * 2 ^ (m - m' - m'')) * i.val + (2 ^ (m - m' - m'') * x.val + y.val) := by
  simp [registerEquiv, finProdFinEquiv]
  ring

theorem registerEquiv_symm_apply {m m' m'' : ℕ} (hm : m' + m'' ≤ m)
    (p : Fin (2 ^ m') × Fin (2 ^ m'') × Fin (2 ^ (m - m' - m''))) :
    registerEquiv hm ((registerEquiv hm).symm p) = p :=
  (registerEquiv hm).apply_symm_apply p

/-! ### Quantum query operators and modular-negation inversion -/

/-- Computational-basis permutation induced by a quantum query `Q` on a function `f : D → R`,
adding $\beta(f(\tau(i))) \bmod 2^{m''}$ into the second register when $i \in Z$. -/
noncomputable def queryPerm {D R : Type*}
    (Q : QuantumQuery D R) (f : D → R) : Equiv.Perm (Fin (2 ^ Q.m)) :=
  let regPerm :
      Equiv.Perm (Fin (2 ^ Q.m') × Fin (2 ^ Q.m'') × Fin (2 ^ (Q.m - Q.m' - Q.m''))) :=
    { toFun := fun p ↦ by
        classical
        exact if hi : p.1 ∈ Q.Z then
          (p.1, addMod p.2.1 (Q.β (f (Q.τ ⟨p.1, hi⟩))), p.2.2)
        else p
      invFun := fun p ↦ by
        classical
        exact if hi : p.1 ∈ Q.Z then
          (p.1, subMod p.2.1 (Q.β (f (Q.τ ⟨p.1, hi⟩))), p.2.2)
        else p
      left_inv := fun p ↦ by
        classical
        by_cases hi : p.1 ∈ Q.Z <;> simp [hi]
      right_inv := fun p ↦ by
        classical
        by_cases hi : p.1 ∈ Q.Z <;> simp [hi] }
  ((registerEquiv Q.hm).trans regPerm).trans (registerEquiv Q.hm).symm

theorem queryPerm_apply_register_mem {D R : Type*}
    (Q : QuantumQuery D R) (f : D → R)
    {i : Fin (2 ^ Q.m')} (hi : i ∈ Q.Z)
    (x : Fin (2 ^ Q.m'')) (y : Fin (2 ^ (Q.m - Q.m' - Q.m''))) :
    Q.queryPerm f ((registerEquiv Q.hm).symm (i, x, y)) =
      (registerEquiv Q.hm).symm (i, addMod x (Q.β (f (Q.τ ⟨i, hi⟩))), y) := by
  classical
  simp [queryPerm, hi]

theorem queryPerm_apply_register_notMem {D R : Type*}
    (Q : QuantumQuery D R) (f : D → R)
    {i : Fin (2 ^ Q.m')} (hi : i ∉ Q.Z)
    (x : Fin (2 ^ Q.m'')) (y : Fin (2 ^ (Q.m - Q.m' - Q.m''))) :
    Q.queryPerm f ((registerEquiv Q.hm).symm (i, x, y)) =
      (registerEquiv Q.hm).symm (i, x, y) := by
  classical
  simp [queryPerm, hi]

theorem queryPerm_symm_apply_register_mem {D R : Type*}
    (Q : QuantumQuery D R) (f : D → R)
    {i : Fin (2 ^ Q.m')} (hi : i ∈ Q.Z)
    (x : Fin (2 ^ Q.m'')) (y : Fin (2 ^ (Q.m - Q.m' - Q.m''))) :
    (Q.queryPerm f).symm ((registerEquiv Q.hm).symm (i, x, y)) =
      (registerEquiv Q.hm).symm (i, subMod x (Q.β (f (Q.τ ⟨i, hi⟩))), y) := by
  classical
  simp [queryPerm, hi]

theorem queryPerm_symm_apply_register_notMem {D R : Type*}
    (Q : QuantumQuery D R) (f : D → R)
    {i : Fin (2 ^ Q.m')} (hi : i ∉ Q.Z)
    (x : Fin (2 ^ Q.m'')) (y : Fin (2 ^ (Q.m - Q.m' - Q.m''))) :
    (Q.queryPerm f).symm ((registerEquiv Q.hm).symm (i, x, y)) =
      (registerEquiv Q.hm).symm (i, x, y) := by
  classical
  simp [queryPerm, hi]

/-- Unitary query operator $Q_f$ on $H_{m(Q)}$ associated with a quantum query `Q` and a function
`f : D → R`. -/
noncomputable def unitary {D R : Type*}
    (Q : QuantumQuery D R) (f : D → R) : QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Q.queryPerm f)

theorem unitary_def {D R : Type*} (Q : QuantumQuery D R) (f : D → R) :
    Q.unitary f = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Q.queryPerm f) :=
  rfl

@[simp]
theorem unitary_single {D R : Type*}
    (Q : QuantumQuery D R) (f : D → R) (k : Fin (2 ^ Q.m)) (c : ℂ) :
    Q.unitary f (EuclideanSpace.single k c) = EuclideanSpace.single (Q.queryPerm f k) c :=
  EuclideanSpace.piLpCongrLeft_single (Q.queryPerm f) k c

theorem unitary_apply_register_mem {D R : Type*}
    (Q : QuantumQuery D R) (f : D → R)
    {i : Fin (2 ^ Q.m')} (hi : i ∈ Q.Z)
    (x : Fin (2 ^ Q.m'')) (y : Fin (2 ^ (Q.m - Q.m' - Q.m''))) :
    Q.unitary f (EuclideanSpace.single ((registerEquiv Q.hm).symm (i, x, y)) 1) =
      EuclideanSpace.single
        ((registerEquiv Q.hm).symm
          (i, ⟨(x.val + (Q.β (f (Q.τ ⟨i, hi⟩))).val) % 2 ^ Q.m'',
            Nat.mod_lt _ (by positivity)⟩, y)) 1 := by
  rw [Q.unitary_single, Q.queryPerm_apply_register_mem f hi x y, addMod_def]

theorem unitary_apply_register_notMem {D R : Type*}
    (Q : QuantumQuery D R) (f : D → R)
    {i : Fin (2 ^ Q.m')} (hi : i ∉ Q.Z)
    (x : Fin (2 ^ Q.m'')) (y : Fin (2 ^ (Q.m - Q.m' - Q.m''))) :
    Q.unitary f (EuclideanSpace.single ((registerEquiv Q.hm).symm (i, x, y)) 1) =
      EuclideanSpace.single ((registerEquiv Q.hm).symm (i, x, y)) 1 := by
  rw [Q.unitary_single, Q.queryPerm_apply_register_notMem f hi x y]

/-- Computational-basis involution negating the $m''$-qubit output register modulo $2^{m''}$. -/
def negXRegisterPerm {m m' m'' : ℕ} (hm : m' + m'' ≤ m) : Equiv.Perm (Fin (2 ^ m)) :=
  let regNeg : Equiv.Perm (Fin (2 ^ m') × Fin (2 ^ m'') × Fin (2 ^ (m - m' - m''))) :=
    { toFun := fun p ↦ (p.1, negMod p.2.1, p.2.2)
      invFun := fun p ↦ (p.1, negMod p.2.1, p.2.2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
  ((registerEquiv hm).trans regNeg).trans (registerEquiv hm).symm

/-- Unitary involution on $H_m$ that negates the $m''$-qubit output register modulo $2^{m''}$.
Conjugating $Q_f$ by this operator implements the inverse query $Q_f^{-1}$ with a single call
to $Q_f$. -/
noncomputable def negXRegisterUnitary {m m' m'' : ℕ} (hm : m' + m'' ≤ m) :
    QubitHilbert m ≃ₗᵢ[ℂ] QubitHilbert m :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (negXRegisterPerm hm)

theorem negXRegisterUnitary_def {m m' m'' : ℕ} (hm : m' + m'' ≤ m) :
    negXRegisterUnitary hm = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (negXRegisterPerm hm) :=
  rfl

@[simp]
theorem negXRegisterUnitary_single {m m' m'' : ℕ} (hm : m' + m'' ≤ m)
    (k : Fin (2 ^ m)) (c : ℂ) :
    negXRegisterUnitary hm (EuclideanSpace.single k c) =
      EuclideanSpace.single (negXRegisterPerm hm k) c :=
  EuclideanSpace.piLpCongrLeft_single (negXRegisterPerm hm) k c

private lemma piLpCongrLeft_trans {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e₁).trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e₂) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (e₁.trans e₂) := by
  ext v c
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

/-- Modular negation on the output register is self-inverse as a unitary operator. -/
@[simp]
theorem negXRegisterUnitary_trans_self {m m' m'' : ℕ} (hm : m' + m'' ≤ m) :
    (negXRegisterUnitary hm).trans (negXRegisterUnitary hm) = LinearIsometryEquiv.refl ℂ _ := by
  rw [negXRegisterUnitary, piLpCongrLeft_trans]
  ext v k
  have hperm : (negXRegisterPerm hm).trans (negXRegisterPerm hm) = Equiv.refl _ := by
    ext j
    simp [negXRegisterPerm]
  rw [hperm]
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

/-- Conjugating a quantum query operator $Q_f$ by `negXRegisterUnitary` yields its inverse
$Q_f^{-1}$. -/
theorem negXRegisterUnitary_conj_unitary {D R : Type*} (Q : QuantumQuery D R) (f : D → R) :
    ((negXRegisterUnitary Q.hm).trans (Q.unitary f)).trans (negXRegisterUnitary Q.hm) =
      (Q.unitary f).symm := by
  rw [negXRegisterUnitary, unitary, piLpCongrLeft_trans, piLpCongrLeft_trans,
    LinearIsometryEquiv.piLpCongrLeft_symm]
  congr 1
  ext k
  obtain ⟨⟨i, x, y⟩, rfl⟩ := (registerEquiv Q.hm).symm.surjective k
  classical
  by_cases hi : i ∈ Q.Z
  · simp [negXRegisterPerm, queryPerm, hi]
  · simp [negXRegisterPerm, queryPerm, hi]

/-! ### Quantum algorithms and induced probability distributions -/

/-- A single-measurement quantum algorithm $A = (Q, (U_j)_{j=0}^n, b, \varphi)$ from $D \to R$
to $G$ in Heinrich's quantum query model. -/
structure QuantumAlgorithm (D R G : Type*) where
  /-- Underlying quantum query $Q$ accessed by the algorithm. -/
  query : QuantumQuery D R
  /-- Number of query calls $n(A) \in \mathbb{N}$. -/
  numQueries : ℕ
  /-- Sequence of $n(A) + 1$ data-independent unitary operators $U_0, \dots, U_{n(A)}$ on
  $H_{m(Q)}$. -/
  unitaries : Fin (numQueries + 1) → (QubitHilbert query.m ≃ₗᵢ[ℂ] QubitHilbert query.m)
  /-- Initial computational basis state index $b \in \{0, \dots, 2^{m(Q)}-1\}$. -/
  initState : Fin (2 ^ query.m)
  /-- Classical postprocessing map $\varphi : \{0, \dots, 2^{m(Q)}-1\} \to G$. -/
  output : Fin (2 ^ query.m) → G

/-- Recursive evaluation of the alternating unitary sequence
$U_n Q_f U_{n-1} \cdots U_1 Q_f U_0$ for a quantum query `Q` and oracle `f`. -/
noncomputable def evalOpAux {D R : Type*} (Q : QuantumQuery D R) (f : D → R) :
    (n : ℕ) → (Fin (n + 1) → (QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m)) →
    (QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m)
  | 0, U => U 0
  | n + 1, U =>
    ((evalOpAux Q f n (fun j ↦ U j.castSucc)).trans (Q.unitary f)).trans (U (Fin.last (n + 1)))

@[simp]
theorem evalOpAux_zero {D R : Type*} (Q : QuantumQuery D R) (f : D → R)
    (U : Fin 1 → (QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m)) :
    evalOpAux Q f 0 U = U 0 :=
  rfl

@[simp]
theorem evalOpAux_succ {D R : Type*} (Q : QuantumQuery D R) (f : D → R) (n : ℕ)
    (U : Fin (n + 2) → (QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m)) :
    evalOpAux Q f (n + 1) U =
      ((evalOpAux Q f n (fun j ↦ U j.castSucc)).trans (Q.unitary f)).trans
        (U (Fin.last (n + 1))) :=
  rfl

/-- Total unitary operator $A_f = U_n Q_f U_{n-1} \cdots U_1 Q_f U_0$ of a quantum algorithm `A`
evaluated on an oracle `f : D → R`. -/
noncomputable def QuantumAlgorithm.evalOp {D R G : Type*}
    (A : QuantumAlgorithm D R G) (f : D → R) :
    QubitHilbert A.query.m ≃ₗᵢ[ℂ] QubitHilbert A.query.m :=
  evalOpAux A.query f A.numQueries A.unitaries

theorem QuantumAlgorithm.evalOp_def {D R G : Type*}
    (A : QuantumAlgorithm D R G) (f : D → R) :
    A.evalOp f = evalOpAux A.query f A.numQueries A.unitaries :=
  rfl

/-- Final quantum state $A_f |b\rangle \in H_{m(Q)}$ before computational-basis measurement. -/
noncomputable def QuantumAlgorithm.finalState {D R G : Type*}
    (A : QuantumAlgorithm D R G) (f : D → R) : QubitHilbert A.query.m :=
  A.evalOp f (EuclideanSpace.single A.initState 1)

theorem QuantumAlgorithm.finalState_def {D R G : Type*}
    (A : QuantumAlgorithm D R G) (f : D → R) :
    A.finalState f = A.evalOp f (EuclideanSpace.single A.initState 1) :=
  rfl

/-- The final state of any quantum algorithm has unit norm. -/
@[simp]
theorem QuantumAlgorithm.norm_finalState {D R G : Type*}
    (A : QuantumAlgorithm D R G) (f : D → R) :
    ‖A.finalState f‖ = 1 := by
  rw [QuantumAlgorithm.finalState_def, LinearIsometryEquiv.norm_map]
  simp [EuclideanSpace.single, PiLp.norm_single]

/-- Born-rule normalization: the squared magnitudes of the amplitudes of `A.finalState f` sum
to $1$. -/
theorem QuantumAlgorithm.sum_norm_sq_finalState {D R G : Type*}
    (A : QuantumAlgorithm D R G) (f : D → R) :
    ∑ i : Fin (2 ^ A.query.m), ‖(A.finalState f).ofLp i‖ ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (A.finalState f)
  rw [A.norm_finalState, one_pow] at h
  exact h.symm

/-- Probability $A(f)(C) = \sum_{i \in \varphi^{-1}(C)} |\langle i | A_f | b \rangle|^2$ that
measuring `A.finalState f` and applying `A.output` produces a value in `C`. -/
noncomputable def QuantumAlgorithm.prob {D R G : Type*}
    (A : QuantumAlgorithm D R G) (f : D → R) (C : Set G) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i ↦ A.output i ∈ C), ‖(A.finalState f).ofLp i‖ ^ 2

theorem QuantumAlgorithm.prob_def {D R G : Type*}
    (A : QuantumAlgorithm D R G) (f : D → R) (C : Set G) [DecidablePred (· ∈ C)] :
    A.prob f C = ∑ i ∈ Finset.univ.filter (fun i ↦ A.output i ∈ C),
      ‖(A.finalState f).ofLp i‖ ^ 2 := by
  classical
  unfold QuantumAlgorithm.prob
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext i
  simp

/-- Classical postprocessing of a quantum algorithm `A` by a map `ψ : G → G'`, leaving the query,
query count, unitaries, and initial state unchanged. -/
def QuantumAlgorithm.mapOutput {D R G G' : Type*}
    (A : QuantumAlgorithm D R G) (ψ : G → G') : QuantumAlgorithm D R G' where
  query := A.query
  numQueries := A.numQueries
  unitaries := A.unitaries
  initState := A.initState
  output := ψ ∘ A.output

@[simp]
theorem QuantumAlgorithm.mapOutput_numQueries {D R G G' : Type*}
    (A : QuantumAlgorithm D R G) (ψ : G → G') :
    (A.mapOutput ψ).numQueries = A.numQueries :=
  rfl

@[simp]
theorem QuantumAlgorithm.mapOutput_finalState {D R G G' : Type*}
    (A : QuantumAlgorithm D R G) (ψ : G → G') (f : D → R) :
    (A.mapOutput ψ).finalState f = A.finalState f :=
  rfl

/-- Postprocessing a quantum algorithm pushes forward its output probability distribution. -/
@[simp]
theorem QuantumAlgorithm.prob_postcomp {D R G G' : Type*}
    (A : QuantumAlgorithm D R G) (ψ : G → G') (f : D → R) (C : Set G') :
    (A.mapOutput ψ).prob f C = A.prob f (ψ ⁻¹' C) := by
  classical
  rw [(A.mapOutput ψ).prob_def, A.prob_def]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext i
  simp only [QuantumAlgorithm.mapOutput, Function.comp_apply, Set.mem_preimage]
  rfl

section ProbAPI

variable {D R G : Type*} (A : QuantumAlgorithm D R G) (f : D → R)

theorem QuantumAlgorithm.prob_nonneg (C : Set G) : 0 ≤ A.prob f C := by
  classical
  rw [A.prob_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem QuantumAlgorithm.prob_univ : A.prob f Set.univ = 1 := by
  classical
  rw [A.prob_def]
  simpa using A.sum_norm_sq_finalState f

@[simp]
theorem QuantumAlgorithm.prob_empty : A.prob f ∅ = 0 := by
  classical
  rw [A.prob_def]
  simp

theorem QuantumAlgorithm.prob_mono {C₁ C₂ : Set G} (h : C₁ ⊆ C₂) :
    A.prob f C₁ ≤ A.prob f C₂ := by
  classical
  rw [A.prob_def, A.prob_def]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact h hi
  · intro _ _ _
    exact sq_nonneg _

theorem QuantumAlgorithm.prob_le_one (C : Set G) : A.prob f C ≤ 1 := by
  calc
    A.prob f C ≤ A.prob f Set.univ := A.prob_mono f (Set.subset_univ C)
    _ = 1 := A.prob_univ f

theorem QuantumAlgorithm.prob_compl (C : Set G) : A.prob f Cᶜ = 1 - A.prob f C := by
  classical
  have hsum :
      A.prob f C + A.prob f Cᶜ = ∑ i : Fin (2 ^ A.query.m), ‖(A.finalState f).ofLp i‖ ^ 2 := by
    rw [A.prob_def, A.prob_def]
    simpa [Set.mem_compl_iff] using
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ A.output i ∈ C)
        (fun i ↦ ‖(A.finalState f).ofLp i‖ ^ 2)
  rw [A.sum_norm_sq_finalState] at hsum
  linarith

theorem QuantumAlgorithm.prob_union_le (C₁ C₂ : Set G) :
    A.prob f (C₁ ∪ C₂) ≤ A.prob f C₁ + A.prob f C₂ := by
  classical
  rw [A.prob_def, A.prob_def, A.prob_def]
  let s₁ := Finset.univ.filter (fun i ↦ A.output i ∈ C₁)
  let s₂ := Finset.univ.filter (fun i ↦ A.output i ∈ C₂)
  have hsub : Finset.univ.filter (fun i ↦ A.output i ∈ C₁ ∪ C₂) ⊆ s₁ ∪ s₂ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_union,
      Finset.mem_union, s₁, s₂] at hi ⊢
    exact hi
  have hunion :
      ∑ x ∈ s₁ ∪ s₂, ‖(A.finalState f).ofLp x‖ ^ 2 ≤
        ∑ x ∈ s₁, ‖(A.finalState f).ofLp x‖ ^ 2 + ∑ x ∈ s₂, ‖(A.finalState f).ofLp x‖ ^ 2 := by
    have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂)
      (f := fun x ↦ ‖(A.finalState f).ofLp x‖ ^ 2)
    have hnonneg : 0 ≤ ∑ x ∈ s₁ ∩ s₂, ‖(A.finalState f).ofLp x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans hunion

theorem QuantumAlgorithm.prob_biUnion_le {ι : Type*} (s : Finset ι) (C : ι → Set G) :
    A.prob f (⋃ j ∈ s, C j) ≤ ∑ j ∈ s, A.prob f (C j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hu := A.prob_union_le f (C a) (⋃ j ∈ s, C j)
    linarith

theorem QuantumAlgorithm.prob_iUnion_le {ι : Type*} [Fintype ι] (C : ι → Set G) :
    A.prob f (⋃ j : ι, C j) ≤ ∑ j : ι, A.prob f (C j) := by
  have h := A.prob_biUnion_le f Finset.univ C
  simpa using h

theorem QuantumAlgorithm.prob_disjoint_add {C₁ C₂ : Set G} (h : Disjoint C₁ C₂) :
    A.prob f (C₁ ∪ C₂) = A.prob f C₁ + A.prob f C₂ := by
  classical
  rw [A.prob_def, A.prob_def, A.prob_def]
  let s₁ := Finset.univ.filter (fun i ↦ A.output i ∈ C₁)
  let s₂ := Finset.univ.filter (fun i ↦ A.output i ∈ C₂)
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, s₁, s₂] at hi₁ hi₂
    exact Set.disjoint_left.mp h hi₁ hi₂
  have heq : Finset.univ.filter (fun i ↦ A.output i ∈ C₁ ∪ C₂) = s₁ ∪ s₂ := by
    ext i
    simp [s₁, s₂]
  rw [heq, Finset.sum_union hdisj]

end ProbAPI

/-! ### Constant 0-query quantum algorithm -/

/-- A trivial 0-query quantum algorithm outputting a fixed element `g₀ : G`. -/
noncomputable def constQuantumAlgorithm {D R G : Type*} (d₀ : D) (g₀ : G) :
    QuantumAlgorithm D R G where
  query := {
    m := 0
    m' := 0
    m'' := 0
    hm := le_rfl
    Z := Set.univ
    hZ := ⟨⟨0, by norm_num⟩, trivial⟩
    τ := fun _ ↦ d₀
    β := fun _ ↦ ⟨0, by norm_num⟩
  }
  numQueries := 0
  unitaries := fun _ ↦ LinearIsometryEquiv.refl ℂ _
  initState := ⟨0, by norm_num⟩
  output := fun _ ↦ g₀

@[simp]
theorem constQuantumAlgorithm_numQueries {D R G : Type*} (d₀ : D) (g₀ : G) :
    (constQuantumAlgorithm (R := R) d₀ g₀).numQueries = 0 :=
  rfl

@[simp]
theorem constQuantumAlgorithm_prob_of_mem {D R G : Type*} (d₀ : D) {g₀ : G} (f : D → R)
    {C : Set G} (hg : g₀ ∈ C) :
    (constQuantumAlgorithm (R := R) d₀ g₀).prob f C = 1 := by
  classical
  rw [(constQuantumAlgorithm (R := R) d₀ g₀).prob_def]
  have huniv : Finset.univ.filter
      (fun i ↦ (constQuantumAlgorithm (R := R) d₀ g₀).output i ∈ C) = Finset.univ := by
    ext i
    simp [constQuantumAlgorithm, hg]
  rw [huniv]
  exact (constQuantumAlgorithm (R := R) d₀ g₀).sum_norm_sq_finalState f

@[simp]
theorem constQuantumAlgorithm_prob_of_notMem {D R G : Type*} (d₀ : D) {g₀ : G} (f : D → R)
    {C : Set G} (hg : g₀ ∉ C) :
    (constQuantumAlgorithm (R := R) d₀ g₀).prob f C = 0 := by
  classical
  rw [(constQuantumAlgorithm (R := R) d₀ g₀).prob_def]
  have hempty : Finset.univ.filter
      (fun i ↦ (constQuantumAlgorithm (R := R) d₀ g₀).output i ∈ C) = ∅ := by
    ext i
    simp [constQuantumAlgorithm, hg]
    rfl
  rw [hempty]
  simp

/-! ### Minimal quantum query error -/

section MinQueryError

variable {D R G : Type*} [PseudoMetricSpace G]

/-- Pointwise error of a quantum algorithm `A` for a solution operator `S` at input `f` with
failure probability threshold `θ`, valued in $\mathbb{R}_{\ge 0}^\infty$:
$\inf\{\varepsilon > 0 : A(f)(\overline{B}_\varepsilon(S(f))) \ge 1 - \theta\}$. -/
noncomputable def QuantumAlgorithm.funError (A : QuantumAlgorithm D R G)
    (S : (D → R) → G) (f : D → R) (θ : ℝ) : ℝ≥0∞ :=
  ⨅ (ε : ℝ) (_ : 0 < ε) (_ : 1 - θ ≤ A.prob f (Metric.closedBall (S f) ε)), ENNReal.ofReal ε

/-- Worst-case error of a quantum algorithm `A` for a solution operator `S` over a function class
`F` with failure probability threshold `θ`. -/
noncomputable def QuantumAlgorithm.algError (A : QuantumAlgorithm D R G)
    (S : (D → R) → G) (F : Set (D → R)) (θ : ℝ) : ℝ≥0∞ :=
  ⨆ f ∈ F, A.funError S f θ

/-- The $n$-th minimal quantum query error $e_n^{\mathrm{quant}}(S, F, \theta)$ in
$\mathbb{R}_{\ge 0}^\infty$: the infimum of `A.algError S F θ` over all quantum algorithms `A`
making at most `n` queries. -/
noncomputable def minQueryError (n : ℕ) (S : (D → R) → G) (F : Set (D → R)) (θ : ℝ) : ℝ≥0∞ :=
  ⨅ (A : QuantumAlgorithm D R G) (_ : A.numQueries ≤ n), A.algError S F θ

/-- The $n$-th minimal quantum query error at the standard error probability threshold
$\theta = 1 / 4$. -/
noncomputable def minQueryErrorStd (n : ℕ) (S : (D → R) → G) (F : Set (D → R)) : ℝ≥0∞ :=
  minQueryError n S F (1 / 4)

theorem QuantumAlgorithm.funError_def (A : QuantumAlgorithm D R G)
    (S : (D → R) → G) (f : D → R) (θ : ℝ) :
    A.funError S f θ =
      ⨅ (ε : ℝ) (_ : 0 < ε) (_ : 1 - θ ≤ A.prob f (Metric.closedBall (S f) ε)),
        ENNReal.ofReal ε :=
  rfl

theorem QuantumAlgorithm.algError_def (A : QuantumAlgorithm D R G)
    (S : (D → R) → G) (F : Set (D → R)) (θ : ℝ) :
    A.algError S F θ = ⨆ f ∈ F, A.funError S f θ :=
  rfl

theorem minQueryError_def (n : ℕ) (S : (D → R) → G) (F : Set (D → R)) (θ : ℝ) :
    minQueryError n S F θ =
      ⨅ (A : QuantumAlgorithm D R G) (_ : A.numQueries ≤ n), A.algError S F θ :=
  rfl

theorem minQueryErrorStd_def (n : ℕ) (S : (D → R) → G) (F : Set (D → R)) :
    minQueryErrorStd n S F = minQueryError n S F (1 / 4) :=
  rfl

theorem QuantumAlgorithm.funError_le_of_prob (A : QuantumAlgorithm D R G)
    (S : (D → R) → G) (f : D → R) (θ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hprob : 1 - θ ≤ A.prob f (Metric.closedBall (S f) ε)) :
    A.funError S f θ ≤ ENNReal.ofReal ε :=
  iInf₂_le_of_le ε hε (iInf_le _ hprob)

theorem QuantumAlgorithm.funError_le_of_prob_nonneg (A : QuantumAlgorithm D R G)
    (S : (D → R) → G) (f : D → R) (θ : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hprob : 1 - θ ≤ A.prob f (Metric.closedBall (S f) M)) :
    A.funError S f θ ≤ ENNReal.ofReal M := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hδpos : 0 < (δ : ℝ≥0∞).toReal := ENNReal.toReal_pos (by positivity) (by simp)
  have hεpos : 0 < M + (δ : ℝ≥0∞).toReal := by linarith
  have hsub : Metric.closedBall (S f) M ⊆ Metric.closedBall (S f) (M + (δ : ℝ≥0∞).toReal) :=
    Metric.closedBall_subset_closedBall (by linarith)
  calc
    A.funError S f θ ≤ ENNReal.ofReal (M + (δ : ℝ≥0∞).toReal) :=
      A.funError_le_of_prob S f θ hεpos (hprob.trans (A.prob_mono f hsub))
    _ = ENNReal.ofReal M + ENNReal.ofReal (δ : ℝ≥0∞).toReal :=
      ENNReal.ofReal_add hM (le_of_lt hδpos)
    _ = ENNReal.ofReal M + δ := by simp

theorem QuantumAlgorithm.exists_prob_of_funError_lt (A : QuantumAlgorithm D R G)
    (S : (D → R) → G) (f : D → R) (θ : ℝ) {r : ℝ}
    (hlt : A.funError S f θ < ENNReal.ofReal r) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r ∧ 1 - θ ≤ A.prob f (Metric.closedBall (S f) ε) := by
  rw [QuantumAlgorithm.funError_def] at hlt
  simp only [iInf_lt_iff] at hlt
  rcases hlt with ⟨ε, hε, hprob, hltε⟩
  refine ⟨ε, hε, ?_, hprob⟩
  by_contra hge
  push Not at hge
  exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hge) hltε

theorem QuantumAlgorithm.prob_closedBall_of_funError_lt (A : QuantumAlgorithm D R G)
    (S : (D → R) → G) (f : D → R) (θ : ℝ) {r : ℝ}
    (hlt : A.funError S f θ < ENNReal.ofReal r) :
    1 - θ ≤ A.prob f (Metric.closedBall (S f) r) := by
  rcases A.exists_prob_of_funError_lt S f θ hlt with ⟨ε, _, hεr, hprob⟩
  exact hprob.trans (A.prob_mono f (Metric.closedBall_subset_closedBall (le_of_lt hεr)))

theorem QuantumAlgorithm.funError_antitone_theta (A : QuantumAlgorithm D R G)
    (S : (D → R) → G) (f : D → R) {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    A.funError S f θ₂ ≤ A.funError S f θ₁ := by
  refine le_iInf fun ε ↦ le_iInf fun hε ↦ le_iInf fun hprob ↦ ?_
  exact A.funError_le_of_prob S f θ₂ hε (by linarith)

theorem minQueryError_le_of_alg {n : ℕ} (A : QuantumAlgorithm D R G)
    (hA : A.numQueries ≤ n) (S : (D → R) → G) (F : Set (D → R)) (θ : ℝ) :
    minQueryError n S F θ ≤ A.algError S F θ :=
  iInf₂_le A hA

/-- Allowing more queries cannot increase the minimal quantum query error. -/
theorem minQueryError_antitone_queries {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂)
    (S : (D → R) → G) (F : Set (D → R)) (θ : ℝ) :
    minQueryError n₂ S F θ ≤ minQueryError n₁ S F θ :=
  le_iInf₂ fun A hA ↦ minQueryError_le_of_alg A (hA.trans hn) S F θ

/-- Enlarging the function class cannot decrease the minimal quantum query error. -/
theorem minQueryError_mono_set (n : ℕ) (S : (D → R) → G) {F₁ F₂ : Set (D → R)}
    (hF : F₁ ⊆ F₂) (θ : ℝ) :
    minQueryError n S F₁ θ ≤ minQueryError n S F₂ θ := by
  refine le_iInf₂ fun A hA ↦ (minQueryError_le_of_alg A hA S F₁ θ).trans ?_
  exact iSup₂_le fun f hf ↦ le_iSup₂ (f := fun f (_ : f ∈ F₂) ↦ A.funError S f θ) f (hF hf)

/-- Increasing the allowed failure probability threshold cannot increase the minimal quantum
query error. -/
theorem minQueryError_antitone_theta (n : ℕ) (S : (D → R) → G) (F : Set (D → R))
    {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    minQueryError n S F θ₂ ≤ minQueryError n S F θ₁ := by
  refine le_iInf₂ fun A hA ↦ (minQueryError_le_of_alg A hA S F θ₂).trans ?_
  exact iSup₂_le fun f hf ↦
    (A.funError_antitone_theta S f hθ).trans
      (le_iSup₂ (f := fun f (_ : f ∈ F) ↦ A.funError S f θ₁) f hf)

/-- The minimal quantum query error depends on the solution operator `S` only through its values
on `F`. -/
theorem minQueryError_congr_on (n : ℕ) {S₁ S₂ : (D → R) → G} (F : Set (D → R)) (θ : ℝ)
    (hS : ∀ f ∈ F, S₁ f = S₂ f) :
    minQueryError n S₁ F θ = minQueryError n S₂ F θ := by
  simp only [minQueryError_def, QuantumAlgorithm.algError_def]
  congr 1; ext A; congr 1; ext _
  congr 1; ext f; congr 1; ext hf
  rw [QuantumAlgorithm.funError_def, QuantumAlgorithm.funError_def, hS f hf]

/-- Zero-query upper bound: if `S f` lies within distance `M ≥ 0` of a fixed point `g₀` for all
`f ∈ F`, then for every `θ ≥ 0` the 0-query error is at most `ENNReal.ofReal M`. -/
theorem minQueryError_zero_query_le [Nonempty D] (S : (D → R) → G) (F : Set (D → R))
    (θ : ℝ) (hθ : 0 ≤ θ) (g₀ : G) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ f ∈ F, dist (S f) g₀ ≤ M) :
    minQueryError 0 S F θ ≤ ENNReal.ofReal M := by
  let A := constQuantumAlgorithm (R := R) (Classical.arbitrary D) g₀
  refine (minQueryError_le_of_alg A le_rfl S F θ).trans (iSup₂_le fun f hf ↦ ?_)
  apply A.funError_le_of_prob_nonneg S f θ hM
  have hmem : g₀ ∈ Metric.closedBall (S f) M := by
    rw [Metric.mem_closedBall, dist_comm]
    exact hbound f hf
  rw [constQuantumAlgorithm_prob_of_mem _ f hmem]
  linarith

/-- A solution operator that is constant on `F` has zero minimal quantum query error for every
query budget `n` and every `θ ≥ 0`. -/
theorem minQueryError_eq_zero_of_const [Nonempty D] (n : ℕ) (S : (D → R) → G) (F : Set (D → R))
    (θ : ℝ) (hθ : 0 ≤ θ) (g₀ : G) (hconst : ∀ f ∈ F, S f = g₀) :
    minQueryError n S F θ = 0 := by
  apply le_antisymm _ bot_le
  calc
    minQueryError n S F θ ≤ minQueryError 0 S F θ :=
      minQueryError_antitone_queries (Nat.zero_le n) S F θ
    _ ≤ ENNReal.ofReal 0 :=
      minQueryError_zero_query_le S F θ hθ g₀ le_rfl (fun f hf ↦ by simp [hconst f hf])
    _ = 0 := ENNReal.ofReal_zero

/-- Perturbation stability (Heinrich 2002, Lemma 6(i)): if `S₁` and `S₂` differ pointwise by at
most `δ ≥ 0` on `F`, then `minQueryError n S₁ F θ ≤ minQueryError n S₂ F θ + ENNReal.ofReal δ`. -/
theorem minQueryError_perturbation (n : ℕ) (S₁ S₂ : (D → R) → G) (F : Set (D → R)) (θ : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hdist : ∀ f ∈ F, dist (S₁ f) (S₂ f) ≤ δ) :
    minQueryError n S₁ F θ ≤ minQueryError n S₂ F θ + ENNReal.ofReal δ := by
  conv_rhs => rw [minQueryError_def, ENNReal.iInf_add]
  refine le_iInf fun A ↦ ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hA ↦ (minQueryError_le_of_alg A hA S₁ F θ).trans ?_
  refine iSup₂_le fun f hf ↦ ?_
  have hfun : A.funError S₁ f θ ≤ A.funError S₂ f θ + ENNReal.ofReal δ := by
    conv_rhs => rw [QuantumAlgorithm.funError_def, ENNReal.iInf_add]
    refine le_iInf fun ε ↦ ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun hε ↦ ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun hprob ↦ ?_
    have hsub : Metric.closedBall (S₂ f) ε ⊆ Metric.closedBall (S₁ f) (ε + δ) := by
      intro x hx
      rw [Metric.mem_closedBall] at hx ⊢
      calc
        dist x (S₁ f) ≤ dist x (S₂ f) + dist (S₂ f) (S₁ f) := dist_triangle x (S₂ f) (S₁ f)
        _ ≤ ε + δ := add_le_add hx (by rw [dist_comm]; exact hdist f hf)
    rw [← ENNReal.ofReal_add (le_of_lt hε) hδ]
    exact A.funError_le_of_prob S₁ f θ (by linarith) (hprob.trans (A.prob_mono f hsub))
  exact hfun.trans (add_le_add_left
    (le_iSup₂ (f := fun f (_ : f ∈ F) ↦ A.funError S₂ f θ) f hf) _)

end MinQueryError

section MinQueryErrorNormed

variable {D R G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma funError_smul_le (A : QuantumAlgorithm D R G) (S : (D → R) → G) (f : D → R)
    (θ : ℝ) {c : ℝ} (hc : 0 < c) :
    (A.mapOutput (c • ·)).funError (fun g ↦ c • S g) f θ ≤
      ENNReal.ofReal c * A.funError S f θ := by
  have hc0 : ENNReal.ofReal c ≠ 0 := by positivity
  have hct : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← ENNReal.inv_mul_le_iff hc0 hct]
  rw [QuantumAlgorithm.funError_def]
  refine le_iInf fun ε ↦ le_iInf fun hε ↦ le_iInf fun hprob ↦ ?_
  rw [ENNReal.inv_mul_le_iff hc0 hct, ← ENNReal.ofReal_mul (le_of_lt hc)]
  apply (A.mapOutput (c • ·)).funError_le_of_prob (fun g ↦ c • S g) f θ (mul_pos hc hε)
  rw [A.prob_postcomp]
  have hpre : (c • ·) ⁻¹' Metric.closedBall (c • S f) (c * ε) = Metric.closedBall (S f) ε := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos hc]
    exact mul_le_mul_iff_right₀ hc
  rwa [hpre]

/-- Positive scalar homogeneity of the minimal quantum query error in a real normed space. -/
theorem minQueryError_smul (n : ℕ) (S : (D → R) → G) (F : Set (D → R)) (θ : ℝ)
    {c : ℝ} (hc : 0 < c) :
    minQueryError n (fun f ↦ c • S f) F θ = ENNReal.ofReal c * minQueryError n S F θ := by
  have hle : ∀ (T : (D → R) → G) {a : ℝ}, 0 < a →
      minQueryError n (fun f ↦ a • T f) F θ ≤ ENNReal.ofReal a * minQueryError n T F θ := by
    intro T a ha
    have ha0 : ENNReal.ofReal a ≠ 0 := by positivity
    have hat : ENNReal.ofReal a ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [← ENNReal.inv_mul_le_iff ha0 hat, minQueryError_def]
    refine le_iInf fun A ↦ le_iInf fun hA ↦ ?_
    rw [ENNReal.inv_mul_le_iff ha0 hat]
    refine (minQueryError_le_of_alg (A.mapOutput (a • ·)) hA (fun f ↦ a • T f) F θ).trans ?_
    refine iSup₂_le fun f hf ↦ (funError_smul_le A T f θ ha).trans ?_
    exact mul_le_mul_right (le_iSup₂ (f := fun f (_ : f ∈ F) ↦ A.funError T f θ) f hf) _
  apply le_antisymm (hle S hc)
  have hinv := hle (fun f ↦ c • S f) (inv_pos.mpr hc)
  have hsimp : (fun f ↦ c⁻¹ • (c • S f)) = S := by
    ext f
    rw [inv_smul_smul₀ (ne_of_gt hc)]
  rw [hsimp] at hinv
  calc
    ENNReal.ofReal c * minQueryError n S F θ
      ≤ ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * minQueryError n (fun f ↦ c • S f) F θ) :=
        mul_le_mul_right hinv _
    _ = (ENNReal.ofReal c * ENNReal.ofReal c⁻¹) * minQueryError n (fun f ↦ c • S f) F θ := by
        rw [mul_assoc]
    _ = minQueryError n (fun f ↦ c • S f) F θ := by
        rw [← ENNReal.ofReal_mul (le_of_lt hc), mul_inv_cancel₀ (ne_of_gt hc),
          ENNReal.ofReal_one, one_mul]

end MinQueryErrorNormed

/-! ### Nontrivial query separation witnesses -/

/-- Exact 1-query algorithm on `Bool → Bool` evaluating `f true` in `ℝ`. -/
private noncomputable def boolEvalAlg : QuantumAlgorithm Bool Bool ℝ where
  query := {
    m := 1
    m' := 0
    m'' := 1
    hm := le_rfl
    Z := Set.univ
    hZ := ⟨⟨0, by norm_num⟩, trivial⟩
    τ := fun _ ↦ true
    β := fun b ↦ if b then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩
  }
  numQueries := 1
  unitaries := fun _ ↦ LinearIsometryEquiv.refl ℂ _
  initState := ⟨0, by norm_num⟩
  output := fun k ↦ (k.val : ℝ)

/-- Positive non-vacuity witness: evaluating $f \mapsto \mathbf{1}_{f(\mathrm{true})}$ on
`Bool → Bool` has 1-query error $0$ even at failure threshold $\theta = 0$. -/
theorem boolEval_oneQuery_error_eq_zero :
    minQueryError 1 (fun f : Bool → Bool ↦ if f true then (1 : ℝ) else 0) Set.univ 0 = 0 := by
  apply le_antisymm _ bot_le
  refine (minQueryError_le_of_alg boolEvalAlg le_rfl _ _ _).trans (iSup₂_le fun f _ ↦ ?_)
  have hfinal : boolEvalAlg.finalState f =
      EuclideanSpace.single (if f true then (⟨1, by norm_num⟩ : Fin (2 ^ 1))
        else ⟨0, by norm_num⟩) (1 : ℂ) := by
    have hreg0 : (registerEquiv boolEvalAlg.query.hm).symm
        (⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩) =
        (⟨0, by norm_num⟩ : Fin (2 ^ 1)) := by
      apply Fin.ext
      rw [val_registerEquiv_symm]
      simp [boolEvalAlg]
    have hreg1 : (registerEquiv boolEvalAlg.query.hm).symm
        (⟨0, by norm_num⟩, ⟨1, by simp [boolEvalAlg]⟩, ⟨0, by norm_num⟩) =
        (⟨1, by norm_num⟩ : Fin (2 ^ 1)) := by
      apply Fin.ext
      rw [val_registerEquiv_symm]
      simp [boolEvalAlg]
    have hq : boolEvalAlg.query.unitary f
        (EuclideanSpace.single (⟨0, by norm_num⟩ : Fin (2 ^ 1)) 1) =
        EuclideanSpace.single
          (if f true then (⟨1, by norm_num⟩ : Fin (2 ^ 1)) else ⟨0, by norm_num⟩) 1 := by
      rw [← hreg0, boolEvalAlg.query.unitary_apply_register_mem f (Set.mem_univ _)]
      cases hft : f true
      · simp only [boolEvalAlg, hft, Bool.false_eq_true, ↓reduceIte, zero_add, Nat.zero_mod]
        exact congrArg (fun k ↦ EuclideanSpace.single k (1 : ℂ)) hreg0
      · simp only [boolEvalAlg, hft, ↓reduceIte, zero_add]
        have h1mod : 1 % 2 ^ 1 = 1 := by norm_num
        have hfin : (⟨1 % 2 ^ 1, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ 1)) =
            ⟨1, by norm_num⟩ := by ext; exact h1mod
        rw [hfin]
        exact congrArg (fun k ↦ EuclideanSpace.single k (1 : ℂ)) hreg1
    simpa [QuantumAlgorithm.finalState, QuantumAlgorithm.evalOp, boolEvalAlg] using hq
  have hprob : boolEvalAlg.prob f
      (Metric.closedBall (if f true then (1 : ℝ) else 0) 0) = 1 := by
    classical
    let k₀ : Fin (2 ^ 1) := if f true then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩
    have hk₀ : boolEvalAlg.output k₀ ∈ Metric.closedBall (if f true then (1 : ℝ) else 0) 0 := by
      cases hft : f true <;> simp [boolEvalAlg, k₀, hft]
    have hsum : ‖(boolEvalAlg.finalState f).ofLp k₀‖ ^ 2 ≤
        boolEvalAlg.prob f (Metric.closedBall (if f true then (1 : ℝ) else 0) 0) := by
      rw [boolEvalAlg.prob_def]
      refine Finset.single_le_sum (f := fun i ↦ ‖(boolEvalAlg.finalState f).ofLp i‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) ?_
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩
    have hval : ‖(boolEvalAlg.finalState f).ofLp k₀‖ ^ 2 = 1 := by
      rw [hfinal]
      simp [k₀, EuclideanSpace.single]
    linarith [boolEvalAlg.prob_le_one f (Metric.closedBall (if f true then (1 : ℝ) else 0) 0)]
  have hle := boolEvalAlg.funError_le_of_prob_nonneg
    (fun f : Bool → Bool ↦ if f true then (1 : ℝ) else 0) f 0 le_rfl (by linarith)
  simpa using hle

/-- Negative non-vacuity / separation witness: distinguishing the constant functions
`fun _ ↦ false` and `fun _ ↦ true` with $0$ queries has standard quantum query error at least
$1 / 2$. -/
theorem boolEval_zeroQuery_error_ge_half :
    ENNReal.ofReal (1 / 2) ≤
      minQueryErrorStd 0 (fun f : Bool → Bool ↦ if f true then (1 : ℝ) else 0)
        {fun _ ↦ false, fun _ ↦ true} := by
  let S : (Bool → Bool) → ℝ := fun f ↦ if f true then 1 else 0
  let F : Set (Bool → Bool) := {fun _ ↦ false, fun _ ↦ true}
  let f₀ : Bool → Bool := fun _ ↦ false
  let f₁ : Bool → Bool := fun _ ↦ true
  refine le_iInf₂ fun A hA ↦ ?_
  have hnum : A.numQueries = 0 := Nat.eq_zero_of_le_zero hA
  have hstate : A.finalState f₀ = A.finalState f₁ := by
    simp only [QuantumAlgorithm.finalState_def, QuantumAlgorithm.evalOp_def]
    cases A with
    | mk Q n U b φ =>
      dsimp only at hnum ⊢
      subst hnum
      rfl
  have hprob_eq : ∀ C : Set ℝ, A.prob f₀ C = A.prob f₁ C := by
    intro C
    classical
    simp only [QuantumAlgorithm.prob, hstate]
  by_contra hlt
  push Not at hlt
  have hf₀ : A.funError S f₀ (1 / 4) < ENNReal.ofReal (1 / 2) :=
    lt_of_le_of_lt (le_iSup₂ (f := fun f (_ : f ∈ F) ↦ A.funError S f (1 / 4)) f₀ (by simp [F, f₀]))
      hlt
  have hf₁ : A.funError S f₁ (1 / 4) < ENNReal.ofReal (1 / 2) :=
    lt_of_le_of_lt (le_iSup₂ (f := fun f (_ : f ∈ F) ↦ A.funError S f (1 / 4)) f₁ (by simp [F, f₁]))
      hlt
  rcases A.exists_prob_of_funError_lt S f₀ (1 / 4) hf₀ with ⟨ε₀, _, hε₀, hprob₀⟩
  rcases A.exists_prob_of_funError_lt S f₁ (1 / 4) hf₁ with ⟨ε₁, _, hε₁, hprob₁⟩
  rw [← hprob_eq] at hprob₁
  have hdisj : Disjoint (Metric.closedBall (S f₀) ε₀) (Metric.closedBall (S f₁) ε₁) := by
    rw [Set.disjoint_left]
    intro x hx₀ hx₁
    simp only [Metric.mem_closedBall, Real.dist_eq, S, f₀, f₁, Bool.false_eq_true, ↓reduceIte,
      sub_zero] at hx₀ hx₁
    have h1 : (1 : ℝ) ≤ |x| + |x - 1| := by
      have hsub : |(x : ℝ) - (x - 1)| ≤ |x| + |x - 1| := abs_sub x (x - 1)
      have heq : (x : ℝ) - (x - 1) = 1 := by ring
      rw [heq, abs_one] at hsub
      exact hsub
    linarith
  have hsum := A.prob_disjoint_add f₀ hdisj
  have hle1 := A.prob_le_one f₀ (Metric.closedBall (S f₀) ε₀ ∪ Metric.closedBall (S f₁) ε₁)
  linarith

/-! ### Unitary circuit composition and ancilla-lifting utilities -/

/-- Concatenate two alternating unitary sequences for `n₁` and `n₂` queries by composing the
boundary unitaries `U₁ (Fin.last n₁)` and `U₂ 0`. -/
noncomputable def appendUnitaries {m n₁ n₂ : ℕ}
    (U₁ : Fin (n₁ + 1) → (QubitHilbert m ≃ₗᵢ[ℂ] QubitHilbert m))
    (U₂ : Fin (n₂ + 1) → (QubitHilbert m ≃ₗᵢ[ℂ] QubitHilbert m)) :
    Fin (n₁ + n₂ + 1) → (QubitHilbert m ≃ₗᵢ[ℂ] QubitHilbert m) :=
  fun i ↦
    if h : i.val < n₁ then U₁ ⟨i.val, by omega⟩
    else if h' : i.val = n₁ then (U₁ (Fin.last n₁)).trans (U₂ 0)
    else U₂ ⟨i.val - n₁, by omega⟩

/-- Evaluating `appendUnitaries U₁ U₂` composes the evaluation operators of `U₁` and `U₂`. -/
theorem evalOpAux_appendUnitaries {D R : Type*} (Q : QuantumQuery D R) (f : D → R)
    {n₁ n₂ : ℕ}
    (U₁ : Fin (n₁ + 1) → (QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m))
    (U₂ : Fin (n₂ + 1) → (QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m)) :
    evalOpAux Q f (n₁ + n₂) (appendUnitaries U₁ U₂) =
      (evalOpAux Q f n₁ U₁).trans (evalOpAux Q f n₂ U₂) := by
  induction n₂ with
  | zero =>
    cases n₁ with
    | zero => simp [appendUnitaries]
    | succ k =>
      have hcast : (fun j : Fin (k + 1) ↦ appendUnitaries U₁ U₂ j.castSucc) =
          fun j ↦ U₁ j.castSucc := by
        funext j; simp only [appendUnitaries, Fin.val_castSucc, j.isLt, ↓reduceDIte]; rfl
      have hlast : appendUnitaries U₁ U₂ (Fin.last (k + 1)) =
          (U₁ (Fin.last (k + 1))).trans (U₂ 0) := by simp [appendUnitaries]
      simp only [Nat.add_zero, evalOpAux_succ, evalOpAux_zero, hcast, hlast]
      exact (LinearIsometryEquiv.trans_assoc _ _ _).symm
  | succ k ih =>
    have hcast : (fun j : Fin (n₁ + k + 1) ↦ appendUnitaries U₁ U₂ j.castSucc) =
        appendUnitaries U₁ (fun j : Fin (k + 1) ↦ U₂ j.castSucc) := by
      funext j; simp only [appendUnitaries, Fin.val_castSucc]; split_ifs <;> rfl
    have hlast : appendUnitaries U₁ U₂ (Fin.last (n₁ + (k + 1))) = U₂ (Fin.last (k + 1)) := by
      have h1 : ¬ n₁ + (k + 1) < n₁ := by omega
      have h2 : n₁ + (k + 1) ≠ n₁ := by omega
      simp only [appendUnitaries, Fin.val_last, h1, h2, ↓reduceDIte]; congr 1; ext; simp
    have hstep : evalOpAux Q f (n₁ + (k + 1)) (appendUnitaries U₁ U₂) =
        ((evalOpAux Q f (n₁ + k) (fun j ↦ appendUnitaries U₁ U₂ j.castSucc)).trans
          (Q.unitary f)).trans (appendUnitaries U₁ U₂ (Fin.last (n₁ + (k + 1)))) := rfl
    rw [hstep, hcast, hlast, ih (fun j ↦ U₂ j.castSucc)]
    simp only [evalOpAux_succ]; ext v k'; rfl

/-- Single-query unitary sequence implementing $V_2 Q_f V_1$. -/
noncomputable def singleQueryUnitaries {m : ℕ}
    (V₁ V₂ : QubitHilbert m ≃ₗᵢ[ℂ] QubitHilbert m) :
    Fin 2 → (QubitHilbert m ≃ₗᵢ[ℂ] QubitHilbert m) :=
  fun i ↦ if i.val = 0 then V₁ else V₂

theorem evalOpAux_singleQueryUnitaries {D R : Type*} (Q : QuantumQuery D R) (f : D → R)
    (V₁ V₂ : QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m) :
    evalOpAux Q f 1 (singleQueryUnitaries V₁ V₂) = (V₁.trans (Q.unitary f)).trans V₂ := by
  simp [evalOpAux, singleQueryUnitaries]

/-- Sequential composition of a finite family of linear isometry equivalences. -/
noncomputable def composeFin {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    (k : ℕ) → (Fin k → (H ≃ₗᵢ[ℂ] H)) → (H ≃ₗᵢ[ℂ] H)
  | 0, _ => LinearIsometryEquiv.refl ℂ H
  | k + 1, T => (composeFin k (fun j ↦ T j.castSucc)).trans (T (Fin.last k))

@[simp]
theorem composeFin_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Fin 0 → (H ≃ₗᵢ[ℂ] H)) : composeFin 0 T = LinearIsometryEquiv.refl ℂ H := rfl

/-- Sequential composition of a finite family of permutations. -/
def composePerm {α : Type*} : (k : ℕ) → (Fin k → Equiv.Perm α) → Equiv.Perm α
  | 0, _ => Equiv.refl α
  | k + 1, ps => (composePerm k (fun j ↦ ps j.castSucc)).trans (ps (Fin.last k))

@[simp]
theorem composePerm_zero {α : Type*} (ps : Fin 0 → Equiv.Perm α) :
    composePerm 0 ps = Equiv.refl α := rfl

@[simp]
theorem composePerm_succ {α : Type*} (k : ℕ) (ps : Fin (k + 1) → Equiv.Perm α) :
    composePerm (k + 1) ps =
      (composePerm k (fun j ↦ ps j.castSucc)).trans (ps (Fin.last k)) := rfl

theorem piLpCongrLeft_trans_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e₁).trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e₂) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (e₁.trans e₂) :=
  piLpCongrLeft_trans e₁ e₂

theorem composeFin_piLpCongrLeft {α : Type*} [Fintype α] :
    (k : ℕ) → (ps : Fin k → Equiv.Perm α) →
    composeFin k (fun j ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ps j)) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (composePerm k ps)
  | 0, _ => by
    ext v c
    simp [composeFin, composePerm, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  | k + 1, ps => by
    change (composeFin k (fun j ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ps j.castSucc))).trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ps (Fin.last k))) = _
    rw [composeFin_piLpCongrLeft k (fun j ↦ ps j.castSucc), piLpCongrLeft_trans]; rfl

/-- Concatenate `k` query-circuit blocks of lengths `n j` into a single sequence of length
`∑ j, n j`. -/
noncomputable def concatUnitariesAux {m : ℕ} :
    (k : ℕ) → (n : Fin k → ℕ) →
    (∀ j : Fin k, Fin (n j + 1) → (QubitHilbert m ≃ₗᵢ[ℂ] QubitHilbert m)) →
    Fin ((∑ j : Fin k, n j) + 1) → (QubitHilbert m ≃ₗᵢ[ℂ] QubitHilbert m)
  | 0, _, _ => fun _ ↦ LinearIsometryEquiv.refl ℂ _
  | k + 1, n, U =>
    fun i ↦ appendUnitaries
      (concatUnitariesAux k (fun j ↦ n j.castSucc) (fun j ↦ U j.castSucc))
      (U (Fin.last k)) (i.cast (by rw [Fin.sum_univ_castSucc]))

theorem evalOpAux_cast {D R : Type*} (Q : QuantumQuery D R) (f : D → R)
    {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (U : Fin (n₂ + 1) → (QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m)) :
    evalOpAux Q f n₁ (fun i ↦ U (i.cast (by rw [h]))) = evalOpAux Q f n₂ U := by
  subst h; rfl

theorem evalOpAux_concatUnitariesAux {D R : Type*} (Q : QuantumQuery D R) (f : D → R) :
    (k : ℕ) → (n : Fin k → ℕ) →
    (U : ∀ j : Fin k, Fin (n j + 1) → (QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m)) →
    evalOpAux Q f (∑ j : Fin k, n j) (concatUnitariesAux k n U) =
      composeFin k (fun j ↦ evalOpAux Q f (n j) (U j))
  | 0, _, _ => rfl
  | k + 1, n, U => by
    have hsum : ∑ j : Fin (k + 1), n j = (∑ j : Fin k, n j.castSucc) + n (Fin.last k) :=
      Fin.sum_univ_castSucc n
    change evalOpAux Q f (∑ j : Fin (k + 1), n j)
      (fun i ↦ appendUnitaries
        (concatUnitariesAux k (fun j ↦ n j.castSucc) (fun j ↦ U j.castSucc))
        (U (Fin.last k)) (i.cast (by rw [hsum]))) = _
    rw [evalOpAux_cast Q f hsum, evalOpAux_appendUnitaries,
      evalOpAux_concatUnitariesAux Q f k (fun j ↦ n j.castSucc) (fun j ↦ U j.castSucc)]
    rfl

/-- Interleave `t` copies of a `nBlock`-query unitary block `B` with `t + 1` unitaries `V`. -/
noncomputable def repeatBlockUnitaries {m nBlock : ℕ} :
    (t : ℕ) →
    (Fin (t + 1) → (QubitHilbert m ≃ₗᵢ[ℂ] QubitHilbert m)) →
    (Fin (nBlock + 1) → (QubitHilbert m ≃ₗᵢ[ℂ] QubitHilbert m)) →
    Fin (nBlock * t + 1) → (QubitHilbert m ≃ₗᵢ[ℂ] QubitHilbert m)
  | 0, V, _ => fun _ ↦ V 0
  | t + 1, V, B =>
    fun i ↦
      appendUnitaries (n₁ := nBlock * t + nBlock) (n₂ := 0)
        (appendUnitaries (n₁ := nBlock * t) (n₂ := nBlock)
          (repeatBlockUnitaries t (fun j ↦ V j.castSucc) B) B)
        (fun _ ↦ V (Fin.last (t + 1))) (i.cast (by ring_nf))

/-- Alternating evaluation $V_t B V_{t-1} \cdots B V_0$ for an abstract unitary operator `B`. -/
noncomputable def evalBlockSeq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H ≃ₗᵢ[ℂ] H) : (t : ℕ) → (Fin (t + 1) → (H ≃ₗᵢ[ℂ] H)) → (H ≃ₗᵢ[ℂ] H)
  | 0, V => V 0
  | t + 1, V => ((evalBlockSeq B t (fun j ↦ V j.castSucc)).trans B).trans (V (Fin.last (t + 1)))

theorem evalBlockSeq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H ≃ₗᵢ[ℂ] H) (V : Fin 1 → (H ≃ₗᵢ[ℂ] H)) : evalBlockSeq B 0 V = V 0 := rfl

@[simp]
theorem evalBlockSeq_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : H ≃ₗᵢ[ℂ] H) (t : ℕ) (V : Fin (t + 2) → (H ≃ₗᵢ[ℂ] H)) :
    evalBlockSeq B (t + 1) V =
      ((evalBlockSeq B t (fun j ↦ V j.castSucc)).trans B).trans (V (Fin.last (t + 1))) := rfl

attribute [simp] evalBlockSeq_zero

theorem evalOpAux_repeatBlockUnitaries {D R : Type*} (Q : QuantumQuery D R) (f : D → R)
    {nBlock : ℕ}
    (B : Fin (nBlock + 1) → (QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m)) :
    (t : ℕ) → (V : Fin (t + 1) → (QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m)) →
    evalOpAux Q f (nBlock * t) (repeatBlockUnitaries t V B) =
      evalBlockSeq (evalOpAux Q f nBlock B) t V
  | 0, _ => rfl
  | s + 1, V => by
    have hmul : nBlock * (s + 1) = (nBlock * s + nBlock) + 0 := by ring
    change evalOpAux Q f (nBlock * (s + 1))
      (fun i ↦ appendUnitaries (n₁ := nBlock * s + nBlock) (n₂ := 0)
        (appendUnitaries (n₁ := nBlock * s) (n₂ := nBlock)
          (repeatBlockUnitaries s (fun j ↦ V j.castSucc) B) B)
        (fun _ ↦ V (Fin.last (s + 1))) (i.cast (by rw [hmul]))) = _
    rw [evalOpAux_cast Q f hmul, evalOpAux_appendUnitaries, evalOpAux_appendUnitaries,
      evalOpAux_zero, evalOpAux_repeatBlockUnitaries Q f B s (fun j ↦ V j.castSucc)]
    rfl

/-- Tensor-product extension $U \otimes I$ acting on the first factor of
`EuclideanSpace ℂ (α × β)`. -/
noncomputable def tensorRight {α β : Type*} [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ (α × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × β) where
  toFun v := WithLp.toLp 2 (fun p ↦ (U (WithLp.toLp 2 (fun a ↦ v.ofLp (a, p.2)))).ofLp p.1)
  invFun v := WithLp.toLp 2 (fun p ↦ (U.symm (WithLp.toLp 2 (fun a ↦ v.ofLp (a, p.2)))).ofLp p.1)
  map_add' v w := by
    ext ⟨a, b⟩
    change (U (WithLp.toLp 2 (fun a' ↦ v.ofLp (a', b)) +
        WithLp.toLp 2 (fun a' ↦ w.ofLp (a', b)))).ofLp a = _
    rw [map_add]; rfl
  map_smul' c v := by
    ext ⟨a, b⟩
    change (U (c • WithLp.toLp 2 (fun a' ↦ v.ofLp (a', b)))).ofLp a = _
    rw [map_smul]; rfl
  left_inv v := by ext ⟨a, b⟩; simp
  right_inv v := by ext ⟨a, b⟩; simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h := EuclideanSpace.norm_sq_eq (U (WithLp.toLp 2 (fun a ↦ v.ofLp (a, b))))
    rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq] at h
    exact h.symm

/-- Isometric embedding $v \mapsto v \otimes |b_0\rangle$ into `EuclideanSpace ℂ (α × β)`. -/
noncomputable def embedAncilla {α β : Type*}
    (b₀ : β) (v : EuclideanSpace ℂ α) : EuclideanSpace ℂ (α × β) := by
  classical
  exact WithLp.toLp 2 (fun p ↦ if p.2 = b₀ then v.ofLp p.1 else 0)

theorem embedAncilla_single {α β : Type*} [DecidableEq α] [DecidableEq β]
    (b₀ : β) (a : α) (c : ℂ) :
    embedAncilla b₀ (EuclideanSpace.single a c) = EuclideanSpace.single (a, b₀) c := by
  classical
  ext ⟨a', b'⟩
  by_cases hb : b' = b₀ <;> by_cases ha : a' = a <;>
    simp [embedAncilla, EuclideanSpace.single, hb, ha]

theorem tensorRight_embedAncilla {α β : Type*} [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (b₀ : β) (v : EuclideanSpace ℂ α) :
    tensorRight U (embedAncilla b₀ v) = embedAncilla b₀ (U v) := by
  classical
  ext ⟨a, b⟩
  by_cases hb : b = b₀
  · subst hb
    have hslice : WithLp.toLp 2 (fun a' ↦ (embedAncilla b v).ofLp (a', b)) = v := by
      ext a'; simp [embedAncilla]
    change (U (WithLp.toLp 2 (fun a' ↦ (embedAncilla b v).ofLp (a', b)))).ofLp a = _
    rw [hslice]; simp [embedAncilla]
  · have hslice : WithLp.toLp 2 (fun a' ↦ (embedAncilla b₀ v).ofLp (a', b)) = 0 := by
      ext a'; simp [embedAncilla, hb]
    change (U (WithLp.toLp 2 (fun a' ↦ (embedAncilla b₀ v).ofLp (a', b)))).ofLp a = _
    rw [hslice, map_zero]; simp [embedAncilla, hb]

theorem piLpCongrLeft_embedAncilla {α β : Type*} [Fintype α] [Fintype β]
    (π : Equiv.Perm (α × β)) (p : Equiv.Perm α) (b₀ : β)
    (hπ : ∀ a : α, π (a, b₀) = (p a, b₀)) (v : EuclideanSpace ℂ α) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ π (embedAncilla b₀ v) =
      embedAncilla b₀ (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ p v) := by
  classical
  ext ⟨a, b⟩
  simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', embedAncilla,
    WithLp.ofLp_toLp]
  by_cases hb : b = b₀
  · subst hb
    have hsymm : π.symm (a, b) = (p.symm a, b) := by
      apply π.injective; rw [Equiv.apply_symm_apply, hπ, Equiv.apply_symm_apply]
    simp [hsymm]
  · have hne : (π.symm (a, b)).2 ≠ b₀ := by
      intro heq
      have h1 := hπ (π.symm (a, b)).1
      have hpair : ((π.symm (a, b)).1, b₀) = π.symm (a, b) := by ext <;> simp [heq]
      rw [hpair, Equiv.apply_symm_apply] at h1
      exact hb (congrArg Prod.snd h1)
    simp [hb, hne]

theorem sum_norm_sq_embedAncilla_equiv {α β γ G : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    (e : α × β ≃ γ) (b₀ : β) (v : EuclideanSpace ℂ α)
    (φ : α → G) (C : Set G) [DecidablePred (· ∈ C)] :
    ∑ g ∈ Finset.univ.filter (fun g ↦ φ (e.symm g).1 ∈ C),
        ‖(LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e (embedAncilla b₀ v)).ofLp g‖ ^ 2 =
      ∑ a ∈ Finset.univ.filter (fun a ↦ φ a ∈ C), ‖v.ofLp a‖ ^ 2 := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hterm : ∀ b : β,
      (if φ (e.symm (e (a, b))).1 ∈ C then
          ‖(LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e (embedAncilla b₀ v)).ofLp (e (a, b))‖ ^ 2
        else 0) = if b = b₀ then (if φ a ∈ C then ‖v.ofLp a‖ ^ 2 else 0) else 0 := by
    intro b
    simp only [Equiv.symm_apply_apply, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft', embedAncilla]
    by_cases hb : b = b₀ <;> by_cases hC : φ a ∈ C <;> simp [hb, hC]
  simp_rw [hterm]; simp

/-- Product state $\bigotimes_{j} v_j$ in `EuclideanSpace ℂ (∀ j : Fin L, α j)`. -/
noncomputable def prodState {L : ℕ} {α : Fin L → Type*}
    (v : ∀ j : Fin L, EuclideanSpace ℂ (α j)) : EuclideanSpace ℂ (∀ j : Fin L, α j) :=
  WithLp.toLp 2 (fun s ↦ ∏ j : Fin L, (v j).ofLp (s j))

@[simp]
theorem prodState_ofLp {L : ℕ} {α : Fin L → Type*}
    (v : ∀ j : Fin L, EuclideanSpace ℂ (α j)) (s : ∀ j : Fin L, α j) :
    (prodState v).ofLp s = ∏ j : Fin L, (v j).ofLp (s j) := rfl

theorem prodState_single {L : ℕ} {α : Fin L → Type*}
    [∀ j, DecidableEq (α j)] (b : ∀ j : Fin L, α j) :
    prodState (fun j ↦ EuclideanSpace.single (b j) (1 : ℂ)) = EuclideanSpace.single b (1 : ℂ) := by
  classical
  ext s
  by_cases hs : s = b
  · subst hs; simp [prodState, EuclideanSpace.single]
  · have hex : ∃ j : Fin L, s j ≠ b j := by
      by_contra hall; push Not at hall; exact hs (funext hall)
    rcases hex with ⟨j₀, hj₀⟩
    have hprod : ∏ j : Fin L, (EuclideanSpace.single (b j) (1 : ℂ)).ofLp (s j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [EuclideanSpace.single, hj₀])
    change (∏ j : Fin L, (EuclideanSpace.single (b j) (1 : ℂ)).ofLp (s j)) = _
    rw [hprod]
    simp [EuclideanSpace.single, hs]

/-- Unitary operator acting as `U` on coordinate `j` and identity on all other coordinates of a
product register space. -/
noncomputable def tensorCoord {L : ℕ} {α : Fin L → Type*} [∀ j, Fintype (α j)]
    (j : Fin L) (U : EuclideanSpace ℂ (α j) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α j)) :
    EuclideanSpace ℂ (∀ r : Fin L, α r) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (∀ r : Fin L, α r) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.piSplitAt j α)).trans
    (tensorRight U)).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.piSplitAt j α)).symm

theorem tensorCoord_prodState {L : ℕ} {α : Fin L → Type*} [∀ j, Fintype (α j)]
    (j : Fin L) (U : EuclideanSpace ℂ (α j) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α j))
    (v : ∀ r : Fin L, EuclideanSpace ℂ (α r)) :
    tensorCoord j U (prodState v) = prodState (Function.update v j (U (v j))) := by
  classical
  ext s
  let e := Equiv.piSplitAt j α
  have h1 : (tensorCoord j U (prodState v)).ofLp s =
      (U (WithLp.toLp 2
        (fun a : α j ↦ (prodState v).ofLp (e.symm (a, (e s).2))))).ofLp (e s).1 := by
    simp only [tensorCoord, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply, Equiv.symm_symm, tensorRight, LinearIsometryEquiv.coe_mk,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, e]
  rw [h1]
  let c : ℂ := ∏ r ∈ Finset.univ.erase j, (v r).ofLp (s r)
  have hslice : WithLp.toLp 2
      (fun a : α j ↦ (prodState v).ofLp (e.symm (a, (e s).2))) = c • v j := by
    ext a
    simp only [prodState, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hne : r ≠ j := (Finset.mem_erase.mp hr).1
      simp [e, Equiv.piSplitAt, hne]
    · simp [e, Equiv.piSplitAt]
  rw [hslice, map_smul, PiLp.smul_apply, smul_eq_mul]
  have hes1 : (e s).1 = s j := rfl
  rw [hes1]
  change c * (U (v j)).ofLp (s j) =
    ∏ r : Fin L, (Function.update v j (U (v j)) r).ofLp (s r)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hne : r ≠ j := (Finset.mem_erase.mp hr).1
  simp [hne]

theorem piLpCongrLeft_updatePerm_prodState {L : ℕ} {α : Fin L → Type*} [∀ j, Fintype (α j)]
    (j : Fin L) (p : Equiv.Perm (α j)) (v : ∀ r : Fin L, EuclideanSpace ℂ (α r)) :
    let π : Equiv.Perm (∀ r : Fin L, α r) :=
      { toFun := fun s ↦ Function.update s j (p (s j))
        invFun := fun s ↦ Function.update s j (p.symm (s j))
        left_inv := fun s ↦ by ext r; by_cases h : r = j <;> simp [h]
        right_inv := fun s ↦ by ext r; by_cases h : r = j <;> simp [h] }
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ π (prodState v) =
      prodState (Function.update v j (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ p (v j))) := by
  classical
  intro π
  ext s
  have hL : (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ π (prodState v)).ofLp s =
      ∏ r : Fin L, (v r).ofLp (π.symm s r) := by
    simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, prodState]
  rw [hL]
  change _ = ∏ r : Fin L, (Function.update v j _ r).ofLp (s r)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 1
  · simp [π, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  · refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hne : r ≠ j := (Finset.mem_erase.mp hr).1
    simp [π, hne]

theorem composePerm_update_fin {α β : Type*} {κ : ℕ}
    (emb : (Fin κ → α) → β) (p : Fin κ → Equiv.Perm β) (init target : Fin κ → α)
    (hstep : ∀ (j : Fin κ) (a : Fin κ → α),
      a j = init j → p j (emb a) = emb (Function.update a j (target j))) :
    ∀ (t : ℕ) (ht : t ≤ κ),
      composePerm t (fun j : Fin t ↦ p ⟨j.val, lt_of_lt_of_le j.isLt ht⟩) (emb init) =
        emb (fun j : Fin κ ↦ if j.val < t then target j else init j)
  | 0, _ => by simp [composePerm]
  | s + 1, hs => by
    change p ⟨s, hs⟩ (composePerm s (fun j : Fin s ↦ p ⟨j.val, by omega⟩) (emb init)) = _
    rw [composePerm_update_fin emb p init target hstep s (Nat.le_of_succ_le hs)]
    rw [hstep ⟨s, hs⟩ _ (by simp)]
    congr 1; funext j
    by_cases hjs : j = ⟨s, hs⟩
    · subst hjs; simp [Function.update_self]
    · rw [Function.update_of_ne hjs]
      have hiff : j.val < s + 1 ↔ j.val < s := by
        have hne : j.val ≠ s := fun h ↦ hjs (Fin.ext h)
        omega
      simp [hiff]

end QuantumQuery

end
