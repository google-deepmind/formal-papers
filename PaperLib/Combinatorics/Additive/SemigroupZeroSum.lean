module

public import PaperLib.GroupTheory.FiniteAbelian.Davenport
public import PaperLib.GroupTheory.Semigroup.Schutzenberger
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.ENat.Lattice
public import Mathlib.GroupTheory.Exponent

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Periodic Commutative Semigroup Invariants, Schützenberger Bridges, and Zero-Sum Constants

Additive-semigroup foundations for algebraic zero-sum theory over commutative semigroups:
periodic monogenic invariants (`posNsmul`, `monogenicIndex`, `monogenicPeriod`, `idempExp`, `idemp`,
`exponent`) and additive `FinMonogenic` formulas; Green's congruence `greenHAddCon`, intrinsic
stabilizers `stabIn`, and Schützenberger group bridges; nonempty finitary sums `finsetSum`,
additively reducible sequences `IsAddReducible`, Davenport constants `davenportConstant` and
`relDavenportConstant`, idempotent-sum-free sequences `IsIdempotentSumFree`, and the
Erdős–Burgess constant `erdosBurgessConstant`; Archimedean and Clifford characterizations; and
nontrivial witnesses on `Additive (Semigroup.FinMonogenic 2 2)` and `ZMod 2`.

## Main declarations

- `AddSemigroup.posNsmul`, `AddSemigroup.monogenicIndex`, `AddSemigroup.monogenicPeriod`,
  `AddSemigroup.idempExp`, `AddSemigroup.idemp`, `AddSemigroup.exponent`,
  `AddSemigroup.idemp_add`, `AddSemigroup.idemp_nsmul`,
  `AddSemigroup.exponent_eq_addMonoid_exponent`.
- `AddCommSemigroup.greenHAddCon`, `AddCommSemigroup.stabIn`,
  `AddCommSemigroup.schutzenbergerPermOpHom_surjective_of_stabIn_nonempty`.
- `AddCommSemigroup.finsetSum`, `AddCommSemigroup.IsId`,
  `AddCommSemigroup.IsAddReducible`, `AddCommSemigroup.davenportConstant`,
  `AddCommSemigroup.relDavenportConstant`,
  `AddCommSemigroup.davenportConstant_lt_top_iff_bddAbove_rel`,
  `AddCommSemigroup.IsIdempotentSumFree`, `AddCommSemigroup.erdosBurgessConstant`.
- `AddCommSemigroup.IsArchimedean`, `AddCommSemigroup.IsArchimedean.subsingleton_idempotent`,
  `AddCommSemigroup.isArchimedean_iff_existsUnique_isIdempotentElem`,
  `AddCommSemigroup.isRegular_iff_forall_memSubgroup`.

## References

* Guoqing Wang, *Semigroup rings and algebraically independent sequences with respect to
  idempotents in commutative semigroups*, arXiv:2509.18724 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

/-! ### 1. Positive Multiples and Periodic Monogenic Invariants -/

namespace AddSemigroup

section PositiveMultiples
variable {S : Type*} [AddSemigroup S]

/-- Positive multiple $n \cdot x$ ($n \in \mathbb{N}_+$) in an additive semigroup $S$. -/
def posNsmul (n : ℕ+) (x : S) : S :=
  Multiplicative.toAdd (Semigroup.ppow (Multiplicative.ofAdd x) n)

lemma posNsmul_def (n : ℕ+) (x : S) :
    posNsmul n x = Multiplicative.toAdd (Semigroup.ppow (Multiplicative.ofAdd x) n) := rfl

@[simp, grind =] theorem ofAdd_posNsmul (n : ℕ+) (x : S) :
    Multiplicative.ofAdd (posNsmul n x) = Semigroup.ppow (Multiplicative.ofAdd x) n := rfl

@[simp, grind =] theorem posNsmul_one (x : S) : posNsmul 1 x = x := rfl

@[simp, grind =] theorem posNsmul_succ (k : ℕ+) (x : S) : posNsmul (k + 1) x = posNsmul k x + x :=
  Semigroup.ppow_succ (Multiplicative.ofAdd x) k

/-- Addition law $(m + n) \cdot x = m \cdot x + n \cdot x$ for positive multiples. -/
theorem posNsmul_add (m n : ℕ+) (x : S) : posNsmul (m + n) x = posNsmul m x + posNsmul n x :=
  Semigroup.ppow_add (Multiplicative.ofAdd x) m n

/-- Multiplication law $(m n) \cdot x = n \cdot (m \cdot x)$ for positive multiples. -/
theorem posNsmul_mul (m n : ℕ+) (x : S) : posNsmul (m * n) x = posNsmul n (posNsmul m x) :=
  Semigroup.ppow_mul (Multiplicative.ofAdd x) m n

/-- Commutativity of positive multiples of a single element. -/
theorem posNsmul_comm (m n : ℕ+) (x : S) :
    posNsmul m x + posNsmul n x = posNsmul n x + posNsmul m x :=
  Semigroup.ppow_comm (Multiplicative.ofAdd x) m n

@[simp, grind =] theorem posNsmul_eq_nsmul {M : Type*} [AddMonoid M] (n : ℕ+) (x : M) :
    posNsmul n x = (n : ℕ) • x := Semigroup.ppow_eq_pow (Multiplicative.ofAdd x) n

/-- Additive homomorphisms preserve `AddSemigroup.posNsmul`. -/
theorem map_posNsmul {T F : Type*} [AddSemigroup T] [FunLike F S T] [AddHomClass F S T]
    (f : F) (n : ℕ+) (x : S) : f (posNsmul n x) = posNsmul n (f x) := by
  induction n using PNat.recOn with
  | one => rfl
  | succ k ih => rw [posNsmul_succ, posNsmul_succ, map_add, ih]

/-- Distributivity of `posNsmul` over addition in a commutative semigroup. -/
theorem posNsmul_add_distrib {C : Type*} [AddCommSemigroup C] (n : ℕ+) (x y : C) :
    posNsmul n (x + y) = posNsmul n x + posNsmul n y := by
  induction n using PNat.recOn with
  | one => rfl
  | succ k ih => rw [posNsmul_succ, posNsmul_succ, posNsmul_succ, ih]; ac_rfl

/-- Positive multiples of an additive idempotent equal the element itself. -/
theorem posNsmul_eq_of_isIdempotentElem {e : S}
    (he : IsIdempotentElem (Multiplicative.ofAdd e)) (n : ℕ+) : posNsmul n e = e :=
  Semigroup.IsIdempotentElem.ppow_eq he n
end PositiveMultiples

section MonogenicInvariants
variable {S : Type*} [AddSemigroup S]

/-- Existence of a monogenic index and period for elements of a periodic additive semigroup. -/
theorem exists_hasIndexPeriod_of_isPeriodic
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (x : S) :
    ∃ m r : ℕ+, Semigroup.HasIndexPeriod (Multiplicative.ofAdd x) m r :=
  Semigroup.exists_hasIndexPeriod_iff_finite_closure_singleton.mpr (hP (Multiplicative.ofAdd x))

/-- Minimal monogenic index $k(x) \in \mathbb{N}_+$ in a periodic additive semigroup $S$. -/
noncomputable def monogenicIndex (hP : Semigroup.IsPeriodic (Multiplicative S)) (x : S) : ℕ+ :=
  Classical.choose (exists_hasIndexPeriod_of_isPeriodic hP x)

lemma monogenicIndex_def (hP : Semigroup.IsPeriodic (Multiplicative S)) (x : S) :
    monogenicIndex hP x = Classical.choose (exists_hasIndexPeriod_of_isPeriodic hP x) := rfl

/-- Minimal monogenic period $n(x) \in \mathbb{N}_+$ in a periodic additive semigroup $S$. -/
noncomputable def monogenicPeriod (hP : Semigroup.IsPeriodic (Multiplicative S)) (x : S) : ℕ+ :=
  Classical.choose (Classical.choose_spec (exists_hasIndexPeriod_of_isPeriodic hP x))

lemma monogenicPeriod_def (hP : Semigroup.IsPeriodic (Multiplicative S)) (x : S) :
    monogenicPeriod hP x =
      Classical.choose (Classical.choose_spec (exists_hasIndexPeriod_of_isPeriodic hP x)) := rfl

/-- Specification: `monogenicIndex hP x` and `monogenicPeriod hP x` satisfy `HasIndexPeriod`. -/
theorem hasIndexPeriod_monogenicIndex_period (hP : Semigroup.IsPeriodic (Multiplicative S))
    (x : S) :
    Semigroup.HasIndexPeriod (Multiplicative.ofAdd x)
      (monogenicIndex hP x) (monogenicPeriod hP x) :=
  Classical.choose_spec (Classical.choose_spec (exists_hasIndexPeriod_of_isPeriodic hP x))

/-- Uniqueness of `monogenicIndex` and `monogenicPeriod` from any `HasIndexPeriod` witness. -/
theorem monogenicIndex_period_eq_of_hasIndexPeriod
    (hP : Semigroup.IsPeriodic (Multiplicative S)) {x : S} {m r : ℕ+}
    (h : Semigroup.HasIndexPeriod (Multiplicative.ofAdd x) m r) :
    monogenicIndex hP x = m ∧ monogenicPeriod hP x = r :=
  (hasIndexPeriod_monogenicIndex_period hP x).eq h

/-- Defining recurrence $k(x) \cdot x = (k(x) + n(x)) \cdot x$. -/
theorem posNsmul_monogenicIndex_add_period (hP : Semigroup.IsPeriodic (Multiplicative S))
    (x : S) :
    posNsmul (monogenicIndex hP x) x = posNsmul (monogenicIndex hP x + monogenicPeriod hP x) x :=
  (hasIndexPeriod_monogenicIndex_period hP x).1

/-- Idempotent exponent $\rho(x) = \lceil k(x) / n(x) \rceil n(x)$ of $x \in S$. -/
noncomputable def idempExp (hP : Semigroup.IsPeriodic (Multiplicative S)) (x : S) : ℕ+ :=
  ⟨(((monogenicIndex hP x : ℕ) + (monogenicPeriod hP x : ℕ) - 1) /
      (monogenicPeriod hP x : ℕ)) * (monogenicPeriod hP x : ℕ),
    Nat.mul_pos (Nat.div_pos (by
      have := (monogenicIndex hP x).pos; have := (monogenicPeriod hP x).pos; omega)
      (monogenicPeriod hP x).pos) (monogenicPeriod hP x).pos⟩

lemma idempExp_def (hP : Semigroup.IsPeriodic (Multiplicative S)) (x : S) :
    (idempExp hP x : ℕ) = (((monogenicIndex hP x : ℕ) + (monogenicPeriod hP x : ℕ) - 1) /
      (monogenicPeriod hP x : ℕ)) * (monogenicPeriod hP x : ℕ) := rfl

private lemma ceil_div_mul_bounds (k n : ℕ) (hn : 0 < n) :
    k ≤ ((k + n - 1) / n) * n ∧ ((k + n - 1) / n) * n ≤ k + n - 1 := by
  have hdiv := Nat.div_add_mod (k + n - 1) n; have hmod := Nat.mod_lt (k + n - 1) hn
  have hmul : ((k + n - 1) / n) * n = n * ((k + n - 1) / n) := Nat.mul_comm _ _
  omega

/-- Lower bound $k(x) \le \rho(x)$. -/
theorem monogenicIndex_le_idempExp (hP : Semigroup.IsPeriodic (Multiplicative S)) (x : S) :
    monogenicIndex hP x ≤ idempExp hP x :=
  (PNat.coe_le_coe _ _).mp (ceil_div_mul_bounds _ _ (monogenicPeriod hP x).pos).1

/-- Upper bound $\rho(x) \le k(x) + n(x) - 1$. -/
theorem idempExp_le_add_sub_one (hP : Semigroup.IsPeriodic (Multiplicative S)) (x : S) :
    (idempExp hP x : ℕ) ≤ (monogenicIndex hP x : ℕ) + (monogenicPeriod hP x : ℕ) - 1 :=
  (ceil_div_mul_bounds _ _ (monogenicPeriod hP x).pos).2

/-- Period divisibility $n(x) \mid \rho(x)$. -/
theorem monogenicPeriod_dvd_idempExp (hP : Semigroup.IsPeriodic (Multiplicative S)) (x : S) :
    (monogenicPeriod hP x : ℕ) ∣ (idempExp hP x : ℕ) :=
  ⟨((monogenicIndex hP x : ℕ) + (monogenicPeriod hP x : ℕ) - 1) / (monogenicPeriod hP x : ℕ),
    Nat.mul_comm _ _⟩

/-- Raising `Multiplicative.ofAdd x` to `idempExp hP x` yields an idempotent element. -/
theorem isIdempotentElem_ppow_idempExp (hP : Semigroup.IsPeriodic (Multiplicative S)) (x : S) :
    IsIdempotentElem (Semigroup.ppow (Multiplicative.ofAdd x) (idempExp hP x)) :=
  Semigroup.isIdempotentElem_ppow_of_dvd (hasIndexPeriod_monogenicIndex_period hP x).1
    (monogenicIndex_le_idempExp hP x) (monogenicPeriod_dvd_idempExp hP x)

private lemma monogenicPeriod_dvd_of_ppow_eq_add {x : S} {k n a r : ℕ+}
    (h : Semigroup.HasIndexPeriod (Multiplicative.ofAdd x) k n) (ha : k ≤ a)
    (heq : Semigroup.ppow (Multiplicative.ofAdd x) a =
      Semigroup.ppow (Multiplicative.ofAdd x) (a + r)) : (n : ℕ) ∣ (r : ℕ) := by
  by_contra hdvd
  let d := (r : ℕ) % (n : ℕ); let q := (r : ℕ) / (n : ℕ)
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
  have hd_lt : d < (n : ℕ) := Nat.mod_lt _ n.pos
  have hr_eq : (r : ℕ) = q * (n : ℕ) + d := by
    have := Nat.div_add_mod (r : ℕ) (n : ℕ); rw [Nat.mul_comm] at this; exact this.symm
  let M : ℕ+ := ⟨(a : ℕ) + 1, Nat.succ_pos _⟩
  have hMn : (a : ℕ) < (M : ℕ) * (n : ℕ) := by
    have := Nat.le_mul_of_pos_right ((a : ℕ) + 1) n.pos; change (a : ℕ) < ((a : ℕ) + 1) * (n : ℕ)
    omega
  let c : ℕ+ := ⟨(k : ℕ) + (M : ℕ) * (n : ℕ) - (a : ℕ), by have := k.pos; omega⟩
  let dP : ℕ+ := ⟨d, hd_pos⟩
  have hac : a + c = k + M * n := PNat.eq (by
    change (a : ℕ) + ((k : ℕ) + (M : ℕ) * (n : ℕ) - (a : ℕ)) = (k : ℕ) + (M : ℕ) * (n : ℕ)
    omega)
  have h1 : Semigroup.ppow (Multiplicative.ofAdd x) k =
      Semigroup.ppow (Multiplicative.ofAdd x) (a + c) := by
    rw [hac, Semigroup.ppow_add_mul_eq_of_le h.1 le_rfl M]
  have h2 : Semigroup.ppow (Multiplicative.ofAdd x) (a + c) =
      Semigroup.ppow (Multiplicative.ofAdd x) (a + r + c) := by
    rw [Semigroup.ppow_add, heq, ← Semigroup.ppow_add]
  have harc_mod : ((a + r + c : ℕ+) : ℕ) ≡ ((k + dP : ℕ+) : ℕ) [MOD (n : ℕ)] := by
    have hac_coe : (a : ℕ) + (c : ℕ) = (k : ℕ) + (M : ℕ) * (n : ℕ) := by
      simpa [PNat.add_coe, PNat.mul_coe] using congrArg PNat.val hac
    have hsum : (a : ℕ) + (r : ℕ) + (c : ℕ) = (k : ℕ) + d + ((M : ℕ) + q) * (n : ℕ) := by
      rw [Nat.add_mul, hr_eq]; omega
    rw [PNat.add_coe, PNat.add_coe, PNat.add_coe, hsum, show (dP : ℕ) = d from rfl,
      Nat.ModEq, Nat.add_mul_mod_self_right]
  have ha_coe : (k : ℕ) ≤ (a : ℕ) := ha
  have h3 := Semigroup.ppow_eq_of_ge_of_modEq h.1 (by rw [PNat.add_coe, PNat.add_coe]; omega)
    (by rw [PNat.add_coe]; omega) harc_mod
  have hnd : (n : ℕ) ≤ d := h.2.2 dP (h1.trans (h2.trans h3)); omega

/-- If $m \cdot x$ is idempotent, then $n(x) \mid m$. -/
theorem monogenicPeriod_dvd_of_isIdempotentElem_ppow
    (hP : Semigroup.IsPeriodic (Multiplicative S)) {x : S} {m : ℕ+}
    (hm : IsIdempotentElem (Semigroup.ppow (Multiplicative.ofAdd x) m)) :
    (monogenicPeriod hP x : ℕ) ∣ (m : ℕ) := by
  have hhip := hasIndexPeriod_monogenicIndex_period hP x
  have heq : Semigroup.ppow (Multiplicative.ofAdd x) m =
      Semigroup.ppow (Multiplicative.ofAdd x) (m + m) := by rw [Semigroup.ppow_add, hm.eq]
  exact monogenicPeriod_dvd_of_ppow_eq_add hhip (hhip.2.1 m m heq) heq

/-- Minimality of `idempExp hP x`: if $m \cdot x$ is idempotent, then `idempExp hP x ≤ m`. -/
theorem idempExp_le_of_isIdempotentElem_ppow
    (hP : Semigroup.IsPeriodic (Multiplicative S)) {x : S} {m : ℕ+}
    (hm : IsIdempotentElem (Semigroup.ppow (Multiplicative.ofAdd x) m)) : idempExp hP x ≤ m := by
  have hhip := hasIndexPeriod_monogenicIndex_period hP x
  have heq : Semigroup.ppow (Multiplicative.ofAdd x) m =
      Semigroup.ppow (Multiplicative.ofAdd x) (m + m) := by rw [Semigroup.ppow_add, hm.eq]
  have hkm : (monogenicIndex hP x : ℕ) ≤ (m : ℕ) := hhip.2.1 m m heq
  obtain ⟨s, hs⟩ := monogenicPeriod_dvd_of_isIdempotentElem_ppow hP hm
  have hle_div : ((monogenicIndex hP x : ℕ) + (monogenicPeriod hP x : ℕ) - 1) /
      (monogenicPeriod hP x : ℕ) ≤ s := by
    rw [Nat.div_le_iff_le_mul_add_pred (monogenicPeriod hP x).pos, ← hs]; omega
  rw [← PNat.coe_le_coe, idempExp_def, hs, Nat.mul_comm (monogenicPeriod hP x : ℕ) s]
  exact Nat.mul_le_mul_right _ hle_div

/-- Characterization of `idempExp` as the least $m \in \mathbb{N}_+$ with $m \cdot x$
idempotent. -/
theorem idempExp_eq_sInf (hP : Semigroup.IsPeriodic (Multiplicative S)) (x : S) :
    (idempExp hP x : ℕ) = sInf {m : ℕ | ∃ hm : 0 < m,
      IsIdempotentElem (Semigroup.ppow (Multiplicative.ofAdd x) ⟨m, hm⟩)} :=
  le_antisymm (le_csInf ⟨_, (idempExp hP x).pos, isIdempotentElem_ppow_idempExp hP x⟩
      fun _ ⟨hm, hid⟩ ↦ idempExp_le_of_isIdempotentElem_ppow hP (m := ⟨_, hm⟩) hid)
    (Nat.sInf_le ⟨(idempExp hP x).pos, isIdempotentElem_ppow_idempExp hP x⟩)

/-- `idempExp hP x = 1` if and only if $x$ is additively idempotent. -/
theorem idempExp_eq_one_iff (hP : Semigroup.IsPeriodic (Multiplicative S)) (x : S) :
    idempExp hP x = 1 ↔ IsIdempotentElem (Multiplicative.ofAdd x) :=
  ⟨fun h ↦ by simpa [h] using isIdempotentElem_ppow_idempExp hP x,
   fun h ↦ le_antisymm (idempExp_le_of_isIdempotentElem_ppow hP (m := 1) h)
     ((PNat.coe_le_coe _ _).mpr (idempExp hP x).pos)⟩

/-- Unique idempotent $e(x) = \rho(x) \cdot x$ in the monogenic subsemigroup generated by `x`. -/
noncomputable def idemp (hP : Semigroup.IsPeriodic (Multiplicative S)) (x : S) : S :=
  posNsmul (idempExp hP x) x

lemma idemp_def (hP : Semigroup.IsPeriodic (Multiplicative S)) (x : S) :
    idemp hP x = posNsmul (idempExp hP x) x := rfl

/-- `idemp hP x` is additively idempotent. -/
theorem isIdempotentElem_idemp (hP : Semigroup.IsPeriodic (Multiplicative S)) (x : S) :
    IsIdempotentElem (Multiplicative.ofAdd (idemp hP x)) := isIdempotentElem_ppow_idempExp hP x

/-- `idemp hP x + idemp hP x = idemp hP x`. -/
theorem idemp_add_self (hP : Semigroup.IsPeriodic (Multiplicative S)) (x : S) :
    idemp hP x + idemp hP x = idemp hP x := (isIdempotentElem_idemp hP x).eq

/-- `idemp hP x` lies in `Subsemigroup.closure {Multiplicative.ofAdd x}`. -/
theorem ofAdd_idemp_mem_closure (hP : Semigroup.IsPeriodic (Multiplicative S)) (x : S) :
    Multiplicative.ofAdd (idemp hP x) ∈
      Subsemigroup.closure ({Multiplicative.ofAdd x} : Set (Multiplicative S)) :=
  Semigroup.mem_closure_singleton_iff_exists_ppow.mpr ⟨idempExp hP x, rfl⟩

/-- Uniqueness of the idempotent in $\langle x \rangle$. -/
theorem idemp_unique (hP : Semigroup.IsPeriodic (Multiplicative S)) {x e : S} {m : ℕ+}
    (hm : posNsmul m x = e) (he : IsIdempotentElem (Multiplicative.ofAdd e)) :
    e = idemp hP x := by
  have huniq := Semigroup.existsUnique_isIdempotentElem_mem_closure_singleton
    (hP (Multiplicative.ofAdd x))
  have hm_mem : Multiplicative.ofAdd e ∈
      Subsemigroup.closure ({Multiplicative.ofAdd x} : Set (Multiplicative S)) :=
    Semigroup.mem_closure_singleton_iff_exists_ppow.mpr ⟨m, congrArg Multiplicative.ofAdd hm⟩
  exact Multiplicative.ofAdd.injective
    (huniq.unique ⟨hm_mem, he⟩ ⟨ofAdd_idemp_mem_closure hP x, isIdempotentElem_idemp hP x⟩)

@[simp] theorem idemp_idemp (hP : Semigroup.IsPeriodic (Multiplicative S)) (x : S) :
    idemp hP (idemp hP x) = idemp hP x :=
  (idemp_unique hP (m := 1) (posNsmul_one _) (isIdempotentElem_idemp hP x)).symm

/-- `idemp hP x = x` if and only if $x$ is additively idempotent. -/
theorem idemp_eq_self_iff (hP : Semigroup.IsPeriodic (Multiplicative S)) (x : S) :
    idemp hP x = x ↔ IsIdempotentElem (Multiplicative.ofAdd x) :=
  ⟨fun h ↦ h ▸ isIdempotentElem_idemp hP x,
   fun hx ↦ (idemp_unique hP (m := 1) (posNsmul_one x) hx).symm⟩

/-- In any periodic additive semigroup, $e(m \cdot x) = e(x)$ for all $m \in \mathbb{N}_+$. -/
theorem idemp_nsmul (hP : Semigroup.IsPeriodic (Multiplicative S)) (m : ℕ+) (x : S) :
    idemp hP (posNsmul m x) = idemp hP x := by
  have hmul : posNsmul (idempExp hP x) (posNsmul m x) = idemp hP x := by
    rw [← posNsmul_mul, mul_comm, posNsmul_mul, ← idemp_def]
    exact posNsmul_eq_of_isIdempotentElem (isIdempotentElem_idemp hP x) m
  exact (idemp_unique hP hmul (isIdempotentElem_idemp hP x)).symm

/-- In any periodic additive monoid, $e(m \cdot x) = e(x)$ for all $m > 0$. -/
theorem idemp_nsmul_of_pos {M : Type*} [AddMonoid M]
    (hP : Semigroup.IsPeriodic (Multiplicative M)) {m : ℕ} (hm : 0 < m) (x : M) :
    idemp hP (m • x) = idemp hP x := by
  have h : posNsmul ⟨m, hm⟩ x = m • x := posNsmul_eq_nsmul ⟨m, hm⟩ x
  simpa only [← h] using idemp_nsmul hP ⟨m, hm⟩ x

/-- In any periodic commutative additive semigroup, $e(x + y) = e(x) + e(y)$. -/
theorem idemp_add {C : Type*} [AddCommSemigroup C]
    (hP : Semigroup.IsPeriodic (Multiplicative C)) (x y : C) :
    idemp hP (x + y) = idemp hP x + idemp hP y := by
  let m₁ := idempExp hP x; let m₂ := idempExp hP y
  have hmul : posNsmul (m₁ * m₂) (x + y) = idemp hP x + idemp hP y := by
    rw [posNsmul_add_distrib, posNsmul_mul, ← idemp_def,
      posNsmul_eq_of_isIdempotentElem (isIdempotentElem_idemp hP x) m₂,
      mul_comm m₁ m₂, posNsmul_mul, ← idemp_def,
      posNsmul_eq_of_isIdempotentElem (isIdempotentElem_idemp hP y) m₁]
  exact (idemp_unique hP hmul
    ((isIdempotentElem_idemp hP x).mul (isIdempotentElem_idemp hP y))).symm
end MonogenicInvariants

section AddGroupSpecialization
variable {G : Type*} [AddGroup G]

@[simp] theorem idemp_eq_zero (hP : Semigroup.IsPeriodic (Multiplicative G)) (x : G) :
    idemp hP x = 0 := by
  have h : idemp hP x + idemp hP x = idemp hP x := (isIdempotentElem_idemp hP x).eq
  exact add_right_cancel (h.trans (zero_add (idemp hP x)).symm)

@[simp] theorem monogenicIndex_eq_one_of_addGroup (hP : Semigroup.IsPeriodic (Multiplicative G))
    (x : G) : monogenicIndex hP x = 1 := by
  have hhip := hasIndexPeriod_monogenicIndex_period hP x
  have hfin : IsOfFinOrder (Multiplicative.ofAdd x) := by
    obtain ⟨n, hn⟩ := hP.exists_isIdempotentElem_ppow (Multiplicative.ofAdd x)
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨(n : ℕ), n.pos, ?_⟩
    rw [← Semigroup.ppow_eq_pow]; exact IsIdempotentElem.iff_eq_one.mp hn
  let r : ℕ+ := ⟨orderOf (Multiplicative.ofAdd x), hfin.orderOf_pos⟩
  have h1r : Semigroup.ppow (Multiplicative.ofAdd x) 1 =
      Semigroup.ppow (Multiplicative.ofAdd x) (1 + r) := by
    rw [Semigroup.ppow_one, Semigroup.ppow_add, Semigroup.ppow_one, Semigroup.ppow_eq_pow,
      PNat.mk_coe, pow_orderOf_eq_one, mul_one]
  exact le_antisymm (hhip.2.1 1 r h1r) ((PNat.coe_le_coe _ _).mp (monogenicIndex hP x).pos)

@[simp] theorem monogenicPeriod_eq_addOrderOf (hP : Semigroup.IsPeriodic (Multiplicative G))
    (x : G) : (monogenicPeriod hP x : ℕ) = addOrderOf x := by
  have hhip := hasIndexPeriod_monogenicIndex_period hP x
  have h1 := monogenicIndex_eq_one_of_addGroup hP x
  have heq : x = x + posNsmul (monogenicPeriod hP x) x := by
    have hrec := posNsmul_monogenicIndex_add_period hP x
    rwa [h1, posNsmul_one, posNsmul_add, posNsmul_one] at hrec
  have hns : (monogenicPeriod hP x : ℕ) • x = 0 := by
    rw [← posNsmul_eq_nsmul]; exact add_left_cancel (heq.symm.trans (add_zero x).symm)
  have hfin : IsOfFinAddOrder x :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, (monogenicPeriod hP x).pos, hns⟩
  let ordP : ℕ+ := ⟨addOrderOf x, hfin.addOrderOf_pos⟩
  have h1r : Semigroup.ppow (Multiplicative.ofAdd x) 1 =
      Semigroup.ppow (Multiplicative.ofAdd x) (1 + ordP) := by
    rw [Semigroup.ppow_add, Semigroup.ppow_one, Semigroup.ppow_eq_pow,
      show (ordP : ℕ) = addOrderOf x from rfl, ← ofAdd_nsmul, addOrderOf_nsmul_eq_zero,
      ofAdd_zero, mul_one]
  exact le_antisymm ((PNat.coe_le_coe _ _).mpr (hhip.2.2 ordP (h1 ▸ h1r)))
    (Nat.le_of_dvd (monogenicPeriod hP x).pos (addOrderOf_dvd_of_nsmul_eq_zero hns))

@[simp] theorem idempExp_eq_addOrderOf (hP : Semigroup.IsPeriodic (Multiplicative G)) (x : G) :
    (idempExp hP x : ℕ) = addOrderOf x := by
  have hn : 0 < addOrderOf x := by
    rw [← monogenicPeriod_eq_addOrderOf hP x]; exact (monogenicPeriod hP x).pos
  rw [idempExp_def, monogenicIndex_eq_one_of_addGroup, PNat.one_coe, monogenicPeriod_eq_addOrderOf,
    show 1 + addOrderOf x - 1 = addOrderOf x by omega, Nat.div_self hn, one_mul]
end AddGroupSpecialization

section Exponent
/-- Semigroup exponent $\exp(S) = \mathrm{lcm}\{n(x) : x \in S\} \in \mathbb{N}_+$ (`1` when
empty). -/
noncomputable def exponent (S : Type*) [AddSemigroup S] [Fintype S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) : ℕ+ :=
  ⟨Finset.univ.lcm (fun x : S ↦ (monogenicPeriod hP x : ℕ)),
    Nat.pos_of_ne_zero fun h0 ↦ by
      obtain ⟨x, _, hx0⟩ := Finset.lcm_eq_zero_iff.mp h0
      exact (monogenicPeriod hP x).pos.ne' hx0⟩

theorem coe_exponent (S : Type*) [AddSemigroup S] [Fintype S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) :
    (exponent S hP : ℕ) = Finset.univ.lcm (fun x : S ↦ (monogenicPeriod hP x : ℕ)) := rfl

/-- The monogenic period of every element divides `AddSemigroup.exponent S hP`. -/
theorem monogenicPeriod_dvd_exponent {S : Type*} [AddSemigroup S] [Fintype S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (x : S) :
    (monogenicPeriod hP x : ℕ) ∣ (exponent S hP : ℕ) := Finset.dvd_lcm (Finset.mem_univ x)

@[simp] theorem exponent_eq_one_of_isEmpty (S : Type*) [AddSemigroup S] [Fintype S] [IsEmpty S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) : exponent S hP = 1 :=
  PNat.eq (by rw [coe_exponent, Finset.univ_eq_empty, Finset.lcm_empty, PNat.one_coe])

/-- On any finite additive group $G$, `AddSemigroup.exponent` coincides with
`AddMonoid.exponent`. -/
theorem exponent_eq_addMonoid_exponent (G : Type*) [AddGroup G] [Fintype G]
    (hP : Semigroup.IsPeriodic (Multiplicative G)) :
    (exponent G hP : ℕ) = AddMonoid.exponent G := by
  rw [coe_exponent, ← AddMonoid.lcm_addOrderOf_eq_exponent]
  exact Finset.lcm_congr rfl fun x _ ↦ monogenicPeriod_eq_addOrderOf hP x
end Exponent

section CyclicFormulas
variable {S : Type*} [AddSemigroup S]

/-- Additive cyclic-semigroup addition formula when `HasIndexPeriod (ofAdd x) k n`. -/
theorem posNsmul_add_posNsmul_of_hasIndexPeriod {x : S} {k n : ℕ+}
    (h : Semigroup.HasIndexPeriod (Multiplicative.ofAdd x) k n) (i j : ℕ+) :
    posNsmul i x + posNsmul j x = posNsmul (i + j) x ∧
      (k + n ≤ i + j → ∃ t : ℕ+, (k : ℕ) ≤ (t : ℕ) ∧ (t : ℕ) ≤ (k : ℕ) + (n : ℕ) - 1 ∧
        (t : ℕ) ≡ (i : ℕ) + (j : ℕ) [MOD (n : ℕ)] ∧
        posNsmul i x + posNsmul j x = posNsmul t x) := by
  refine ⟨(posNsmul_add i j x).symm, fun hge ↦ ?_⟩
  have hk_pos := k.pos; have hn_pos := n.pos; let d : ℕ := (i : ℕ) + (j : ℕ) - (k : ℕ)
  have hmod_lt := Nat.mod_lt d hn_pos; let t : ℕ+ := ⟨(k : ℕ) + d % (n : ℕ), by omega⟩
  have hge_nat : (k : ℕ) + (n : ℕ) ≤ (i : ℕ) + (j : ℕ) := hge
  have hmod_eq : (t : ℕ) ≡ (i : ℕ) + (j : ℕ) [MOD (n : ℕ)] := by
    change (k : ℕ) + d % (n : ℕ) ≡ (i : ℕ) + (j : ℕ) [MOD (n : ℕ)]
    rw [show (i : ℕ) + (j : ℕ) = (k : ℕ) + d by omega]
    exact (Nat.mod_modEq d (n : ℕ)).add_left (k : ℕ)
  have hle_t : (k : ℕ) ≤ (t : ℕ) := by change (k : ℕ) ≤ (k : ℕ) + d % (n : ℕ); omega
  refine ⟨t, hle_t, by change (k : ℕ) + d % (n : ℕ) ≤ _; omega, hmod_eq, ?_⟩
  rw [← posNsmul_add]
  exact congrArg Multiplicative.toAdd (Semigroup.ppow_eq_of_ge_of_modEq h.1
    (by rw [PNat.add_coe]; omega) hle_t (by simpa only [PNat.add_coe] using hmod_eq.symm))

/-- Unique $\ell \in [k, k + n - 1]$ divisible by $n$, giving the unique idempotent
$\ell \cdot x$ when `HasIndexPeriod (ofAdd x) k n`. -/
theorem existsUnique_idempotent_Icc_of_hasIndexPeriod {x : S} {k n : ℕ+}
    (h : Semigroup.HasIndexPeriod (Multiplicative.ofAdd x) k n) :
    ∃! ℓ : ℕ+, (k : ℕ) ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) ≤ (k : ℕ) + (n : ℕ) - 1 ∧ (n : ℕ) ∣ (ℓ : ℕ) ∧
      IsIdempotentElem (Multiplicative.ofAdd (posNsmul ℓ x)) := by
  have hbounds := ceil_div_mul_bounds (k : ℕ) (n : ℕ) n.pos
  let ρ : ℕ+ := ⟨(((k : ℕ) + (n : ℕ) - 1) / (n : ℕ)) * (n : ℕ), lt_of_lt_of_le k.pos hbounds.1⟩
  refine ⟨ρ, ⟨hbounds.1, hbounds.2, ⟨_, Nat.mul_comm _ _⟩, Semigroup.isIdempotentElem_ppow_of_dvd
    h.1 ((PNat.coe_le_coe _ _).mp hbounds.1) ⟨_, Nat.mul_comm _ _⟩⟩, ?_⟩
  rintro ℓ ⟨hℓ1, hℓ2, ⟨s, hs⟩, _⟩
  obtain ⟨r, hr⟩ : (n : ℕ) ∣ (ρ : ℕ) := ⟨_, Nat.mul_comm _ _⟩
  have hk_pos := k.pos; have hn_pos := n.pos
  have hρ_le : (ρ : ℕ) ≤ (k : ℕ) + (n : ℕ) - 1 := hbounds.2
  have hρ_ge : (k : ℕ) ≤ (ρ : ℕ) := hbounds.1
  have hdiff_lt : |((ρ : ℕ) : ℤ) - ((ℓ : ℕ) : ℤ)| < (n : ℤ) := by
    rw [abs_lt]; constructor <;> omega
  have hdvd_diff : (n : ℤ) ∣ (((ρ : ℕ) : ℤ) - ((ℓ : ℕ) : ℤ)) := ⟨(r : ℤ) - (s : ℤ), by
    have hρz : ((ρ : ℕ) : ℤ) = (n : ℕ) * r := by exact_mod_cast hr
    have hℓz : ((ℓ : ℕ) : ℤ) = (n : ℕ) * s := by exact_mod_cast hs
    rw [hρz, hℓz, ← Int.mul_sub]⟩
  have h0 : ((ρ : ℕ) : ℤ) - ((ℓ : ℕ) : ℤ) = 0 := by
    by_contra hne
    have hda : (n : ℤ) ∣ |((ρ : ℕ) : ℤ) - ((ℓ : ℕ) : ℤ)| := by
      rcases abs_choice (((ρ : ℕ) : ℤ) - ((ℓ : ℕ) : ℤ)) with h | h <;> rw [h]
      exacts [hdvd_diff, dvd_neg.mpr hdvd_diff]
    have := Int.le_of_dvd (abs_pos.mpr hne) hda; omega
  exact PNat.eq (by omega)

/-- Specialization of the addition formula to `Additive (Semigroup.FinMonogenic k n)`. -/
theorem additive_finMonogenic_gen_add (k n : ℕ+) (i j : ℕ+) :
    let g := Additive.ofMul (Semigroup.FinMonogenic.gen (m := k) (r := n))
    posNsmul i g + posNsmul j g = posNsmul (i + j) g ∧
      (k + n ≤ i + j → ∃ t : ℕ+, (k : ℕ) ≤ (t : ℕ) ∧ (t : ℕ) ≤ (k : ℕ) + (n : ℕ) - 1 ∧
        (t : ℕ) ≡ (i : ℕ) + (j : ℕ) [MOD (n : ℕ)] ∧
        posNsmul i g + posNsmul j g = posNsmul t g) :=
  posNsmul_add_posNsmul_of_hasIndexPeriod (Semigroup.hasIndexPeriod_gen k n) i j

/-- Unique idempotent in `[k, k + n - 1]` divisible by `n` for
`Additive (Semigroup.FinMonogenic k n)`. -/
theorem existsUnique_isIdempotentElem_additive_finMonogenic (k n : ℕ+) :
    let g := Additive.ofMul (Semigroup.FinMonogenic.gen (m := k) (r := n))
    ∃! ℓ : ℕ+, (k : ℕ) ≤ (ℓ : ℕ) ∧ (ℓ : ℕ) ≤ (k : ℕ) + (n : ℕ) - 1 ∧ (n : ℕ) ∣ (ℓ : ℕ) ∧
      IsIdempotentElem (Multiplicative.ofAdd (posNsmul ℓ g)) :=
  existsUnique_idempotent_Icc_of_hasIndexPeriod (Semigroup.hasIndexPeriod_gen k n)
end CyclicFormulas

end AddSemigroup

/-! ### 2. Green's Congruence, Intrinsic Stabilizers, and Schützenberger Bridges -/

namespace AddCommSemigroup

section GreenCongruenceAndStabIn
private lemma greenLLE_ofAdd_iff_greenRLE {S : Type*} [AddCommSemigroup S] {a b : S} :
    Semigroup.GreenLLE (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      Semigroup.GreenRLE (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) := by
  simp only [Semigroup.greenLLE_iff, Semigroup.greenRLE_iff]
  constructor <;> rintro ⟨u, hu⟩ <;> refine ⟨u, ?_⟩ <;> cases u with
  | one => simpa using hu
  | coe s => simpa only [← WithOne.coe_mul, mul_comm] using hu

/-- Green's $\mathcal{H}$-relation as an additive congruence `AddCon S` on a commutative additive
semigroup `S`. -/
def greenHAddCon (S : Type*) [AddCommSemigroup S] : AddCon S where
  r a b := Semigroup.GreenH (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
  iseqv := ⟨fun _ ↦ Semigroup.GreenH.refl _, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
  add' {w x y z} hwx hyz := by
    have hL := hwx.greenL.mul_right (Multiplicative.ofAdd y)
    have hR := hyz.greenR.mul_left (Multiplicative.ofAdd x)
    exact Semigroup.GreenH.trans
      ⟨hL, ⟨greenLLE_ofAdd_iff_greenRLE.mp hL.1, greenLLE_ofAdd_iff_greenRLE.mp hL.2⟩⟩
      ⟨⟨greenLLE_ofAdd_iff_greenRLE.mpr hR.1, greenLLE_ofAdd_iff_greenRLE.mpr hR.2⟩, hR⟩

@[simp, grind =] theorem greenHAddCon_rel_iff {S : Type*} [AddCommSemigroup S] {a b : S} :
    greenHAddCon S a b ↔
      Semigroup.GreenH (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) := Iff.rfl

/-- Canonical quotient homomorphism $S \to_{\mathrm{n}+} S / \mathcal{H}$. -/
def greenHAddConMk (S : Type*) [AddCommSemigroup S] : S →ₙ+ (greenHAddCon S).Quotient :=
  AddCon.mkAddHom (greenHAddCon S)

/-- Finiteness of $(S / \mathcal{H})$ when $S$ is finite. -/
theorem finite_greenHAddCon_quotient (S : Type*) [AddCommSemigroup S] [Finite S] :
    Finite (greenHAddCon S).Quotient := Finite.of_surjective _ Quotient.mk''_surjective

/-- Intrinsic stabilizer $\mathrm{St}(A) = \{c \in S \mid \forall a \in A,\, c + a \in A\}$. -/
def stabIn (S : Type*) [AddSemigroup S] (A : Set S) : Set S := {c | ∀ a ∈ A, c + a ∈ A}

lemma stabIn_def (S : Type*) [AddSemigroup S] (A : Set S) :
    stabIn S A = {c | ∀ a ∈ A, c + a ∈ A} := rfl

@[simp, grind =] theorem mem_stabIn_iff {S : Type*} [AddSemigroup S] {A : Set S} {c : S} :
    c ∈ stabIn S A ↔ ∀ a ∈ A, c + a ∈ A := Iff.rfl

/-- Intrinsic stabilizer $\mathrm{St}(A)$ bundled as an `AddSubsemigroup S`. -/
def stabInAddSubsemigroup (S : Type*) [AddSemigroup S] (A : Set S) : AddSubsemigroup S where
  carrier := stabIn S A
  add_mem' {c₁ c₂} h₁ h₂ a ha := by rw [add_assoc]; exact h₁ (c₂ + a) (h₂ a ha)

@[simp, grind =] theorem coe_stabInAddSubsemigroup (S : Type*) [AddSemigroup S] (A : Set S) :
    (stabInAddSubsemigroup S A : Set S) = stabIn S A := rfl

@[simp, grind =] theorem mem_stabInAddSubsemigroup_iff {S : Type*} [AddSemigroup S] {A : Set S}
    {c : S} : c ∈ stabInAddSubsemigroup S A ↔ c ∈ stabIn S A := Iff.rfl
end GreenCongruenceAndStabIn

section SchutzenbergerBridge
variable {S : Type*} [AddCommSemigroup S]

/-- `c` stabilizes the additive $\mathcal{H}$-class of `a` iff `WithOne.coe (ofAdd c)` belongs
to `Semigroup.schutzenbergerStab (ofAdd a)`. -/
theorem coe_ofAdd_mem_schutzenbergerStab_iff {a c : S} :
    (WithOne.coe (Multiplicative.ofAdd c) : WithOne (Multiplicative S)) ∈
        Semigroup.schutzenbergerStab (Multiplicative.ofAdd a) ↔
      c ∈ stabIn S (Multiplicative.toAdd '' Semigroup.greenHClass (Multiplicative.ofAdd a)) := by
  rw [Semigroup.mem_schutzenbergerStab_iff_mulWithOneRight_mem, mem_stabIn_iff]
  refine ⟨fun hc x ⟨y, hy, hyx⟩ ↦ ?_, fun hc ↦ ?_⟩
  · subst hyx
    have hmem := Semigroup.mulWithOneRight_mem_greenHClass_of_mem
      (Semigroup.mem_schutzenbergerStab_iff_mulWithOneRight_mem.mpr hc) hy
    refine ⟨Multiplicative.ofAdd (c + Multiplicative.toAdd y), ?_, rfl⟩
    change y * Multiplicative.ofAdd c ∈ Semigroup.greenHClass (Multiplicative.ofAdd a) at hmem
    rwa [mul_comm] at hmem
  · obtain ⟨y, hy, hy_eq⟩ := hc a ⟨Multiplicative.ofAdd a, Semigroup.mem_greenHClass_self _, rfl⟩
    have hmul : Semigroup.mulWithOneRight (Multiplicative.ofAdd a)
        (WithOne.coe (Multiplicative.ofAdd c)) = y := by
      change Multiplicative.ofAdd a * Multiplicative.ofAdd c = y
      rw [← ofAdd_add, add_comm, ← show Multiplicative.toAdd y = c + a from hy_eq]; rfl
    rwa [hmul]

/-- In a commutative additive semigroup, `Semigroup.SchutzenbergerGroup (ofAdd a)` is abelian. -/
theorem schutzenbergerGroup_mul_comm (a : S)
    (g₁ g₂ : Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a)) : g₁ * g₂ = g₂ * g₁ := by
  obtain ⟨u₁, hu₁⟩ := Semigroup.schutzenbergerPermOpHom_surjective (Multiplicative.ofAdd a) g₁
  obtain ⟨u₂, hu₂⟩ := Semigroup.schutzenbergerPermOpHom_surjective (Multiplicative.ofAdd a) g₂
  have hcomm : u₁ * u₂ = u₂ * u₁ := Subtype.ext (mul_comm (u₁ : WithOne (Multiplicative S)) _)
  rw [← hu₁, ← hu₂, ← map_mul, hcomm, map_mul]

/-- Commutative group structure on `Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a)`. -/
@[instance_reducible] noncomputable def schutzenbergerGroupCommGroup (a : S) :
    CommGroup (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a)) :=
  { (inferInstance : Group (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a))) with
    mul_comm := schutzenbergerGroup_mul_comm a }

/-- When `stabIn S H_a` is nonempty, `t ↦ schutzenbergerPermOpHom (ofAdd a) ⟨↑(ofAdd t), ...⟩`
surjects onto `Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a)`. -/
theorem schutzenbergerPermOpHom_surjective_of_stabIn_nonempty {a : S}
    (hSt : (stabIn S (Multiplicative.toAdd ''
      Semigroup.greenHClass (Multiplicative.ofAdd a))).Nonempty)
    (g : Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a)) :
    ∃ t : S, ∃ ht : t ∈ stabIn S (Multiplicative.toAdd ''
        Semigroup.greenHClass (Multiplicative.ofAdd a)),
      Semigroup.schutzenbergerPermOpHom (Multiplicative.ofAdd a)
        ⟨WithOne.coe (Multiplicative.ofAdd t),
          coe_ofAdd_mem_schutzenbergerStab_iff.mpr ht⟩ = g := by
  have aux : ∀ h : Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a), h ≠ 1 →
      ∃ t : S, ∃ ht : t ∈ stabIn S (Multiplicative.toAdd ''
          Semigroup.greenHClass (Multiplicative.ofAdd a)),
        Semigroup.schutzenbergerPermOpHom (Multiplicative.ofAdd a)
          ⟨WithOne.coe (Multiplicative.ofAdd t),
            coe_ofAdd_mem_schutzenbergerStab_iff.mpr ht⟩ = h := fun h hh_ne ↦ by
    obtain ⟨u, hu⟩ := Semigroup.schutzenbergerPermOpHom_surjective (Multiplicative.ofAdd a) h
    cases hu1 : (u : WithOne (Multiplicative S)) with
    | one => rw [show u = 1 from Subtype.ext hu1, map_one] at hu; exact False.elim (hh_ne hu.symm)
    | coe s =>
      refine ⟨Multiplicative.toAdd s, coe_ofAdd_mem_schutzenbergerStab_iff.mp
          (hu1 ▸ u.property), ?_⟩
      rw [← hu]; congr 1; exact Subtype.ext hu1.symm
  by_cases hg : g = 1
  · subst hg; obtain ⟨c₀, hc₀⟩ := hSt
    let u₀ : Semigroup.schutzenbergerSubmonoid (Multiplicative.ofAdd a) :=
      ⟨WithOne.coe (Multiplicative.ofAdd c₀), coe_ofAdd_mem_schutzenbergerStab_iff.mpr hc₀⟩
    let g₀ := Semigroup.schutzenbergerPermOpHom (Multiplicative.ofAdd a) u₀
    by_cases hg₀ : g₀ = 1
    · exact ⟨c₀, hc₀, hg₀⟩
    · obtain ⟨d, hd, hd_eq⟩ := aux g₀⁻¹ (inv_ne_one.mpr hg₀)
      have hcd := (stabInAddSubsemigroup S _).add_mem hc₀ hd
      refine ⟨c₀ + d, hcd, ?_⟩
      have hmul : (⟨WithOne.coe (Multiplicative.ofAdd (c₀ + d)),
          coe_ofAdd_mem_schutzenbergerStab_iff.mpr hcd⟩ :
          Semigroup.schutzenbergerSubmonoid (Multiplicative.ofAdd a)) =
          u₀ * ⟨WithOne.coe (Multiplicative.ofAdd d),
            coe_ofAdd_mem_schutzenbergerStab_iff.mpr hd⟩ :=
        Subtype.ext (by simp [u₀, ofAdd_add, WithOne.coe_mul])
      rw [hmul, map_mul]; change g₀ * _ = 1; rw [hd_eq, mul_inv_cancel]
  · exact aux g hg

/-- Four-way equivalence for `greenHClass` in a periodic commutative additive semigroup to be a
subgroup set. -/
theorem isSubgroupSet_greenHClass_tfae_of_isPeriodic
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (a : S) :
    List.TFAE
      [Semigroup.IsSubgroupSet (Semigroup.greenHClass (Multiplicative.ofAdd a)),
       ∃ e ∈ Semigroup.greenHClass (Multiplicative.ofAdd a), IsIdempotentElem e,
       Multiplicative.ofAdd (a + a) ∈ Semigroup.greenHClass (Multiplicative.ofAdd a),
       AddSemigroup.monogenicIndex hP a = 1] := by
  have htfae := Semigroup.isSubgroupSet_greenHClass_tfae (Multiplicative.ofAdd a)
  tfae_have 1 ↔ 2 := htfae.out 4 1
  tfae_have 1 ↔ 3 := htfae.out 4 3
  tfae_have 1 ↔ 4 := by
    rw [← Semigroup.memSubgroup_iff_isSubgroupSet_greenHClass]
    exact (AddSemigroup.hasIndexPeriod_monogenicIndex_period hP a).memSubgroup_iff_index_eq_one
  tfae_finish

/-- When `a` lies in `greenHClass e.val`, its Schützenberger group is isomorphic to
`MaximalSubgroup e`. -/
noncomputable def schutzenbergerGroupEquivMaximalSubgroupOfMem
    {a : S} {e : Semigroup.IdempotentPoset (Multiplicative S)}
    (ha : Multiplicative.ofAdd a ∈ Semigroup.greenHClass e.val) :
    Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a) ≃*
      Semigroup.IdempotentPoset.MaximalSubgroup e :=
  (Semigroup.schutzenbergerGroupEquivOfGreenH ha).trans
    (Semigroup.schutzenbergerGroupEquivMaximalSubgroup e)

/-- Distinct idempotents have disjoint $\mathcal{H}$-classes. -/
theorem disjoint_greenHClass_of_ne_idempotent {e₁ e₂ : Multiplicative S}
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂) (hne : e₁ ≠ e₂) :
    Disjoint (Semigroup.greenHClass e₁) (Semigroup.greenHClass e₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  exact hne (Semigroup.eq_of_mem_greenHClass_of_isIdempotentElem he₁ (hx₂.symm.trans hx₁) he₂).symm

/-- Every subgroup subset of `Multiplicative S` lies in a unique maximal subgroup
$\mathcal{H}$-class. -/
theorem existsUnique_idempotent_subset_greenHClass_of_isSubgroupSet {G : Set (Multiplicative S)}
    (hG : Semigroup.IsSubgroupSet G) :
    ∃! e : Semigroup.IdempotentPoset (Multiplicative S), G ⊆ Semigroup.greenHClass e.val := by
  obtain ⟨e, heG, he_idem, hid, _, hinv⟩ := hG
  refine ⟨⟨e, he_idem⟩, Semigroup.subset_greenHClass_of_isSubgroupSet hid hinv, ?_⟩
  rintro ⟨f, hf_idem⟩ hf_sub
  exact (Semigroup.IdempotentPoset.ext
    (Semigroup.eq_of_mem_greenHClass_of_isIdempotentElem hf_idem (hf_sub heG) he_idem)).symm
end SchutzenbergerBridge

end AddCommSemigroup

/-! ### 3. Semigroup Sequences, Davenport Constants, and Erdős–Burgess Constant -/

namespace AddCommSemigroup

section FinsetSum
private lemma univ_nonempty_of_pos {n : ℕ} (h : 0 < n) :
    (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, h⟩, Finset.mem_univ _⟩

private lemma finset_prod_coe_ne_one {ι M : Type*} [CommSemigroup M] (I : Finset ι)
    (hI : I.Nonempty) (f : ι → M) : ∏ i ∈ I, (WithOne.coe (f i) : WithOne M) ≠ 1 := by
  classical
  obtain ⟨a, ha⟩ := hI; rw [← Finset.mul_prod_erase I _ ha]
  cases ∏ i ∈ I.erase a, (WithOne.coe (f i) : WithOne M) with
  | one => rw [mul_one]; exact WithOne.coe_ne_one
  | coe y => rw [← WithOne.coe_mul]; exact WithOne.coe_ne_one

/-- Sum over a nonempty `Finset ι` in a commutative additive semigroup `S`. -/
@[no_expose] def finsetSum {ι S : Type*} [AddCommSemigroup S] (I : Finset ι) (hI : I.Nonempty)
    (f : ι → S) : S :=
  Multiplicative.toAdd
    (WithOne.unone (finset_prod_coe_ne_one I hI (fun i ↦ Multiplicative.ofAdd (f i))))

private lemma finsetSum_def {ι S : Type*} [AddCommSemigroup S] (I : Finset ι) (hI : I.Nonempty)
    (f : ι → S) :
    finsetSum I hI f = Multiplicative.toAdd
      (WithOne.unone (finset_prod_coe_ne_one I hI (fun i ↦ Multiplicative.ofAdd (f i)))) := rfl

/-- Characterization of `finsetSum` in `WithOne (Multiplicative S)`. -/
theorem coe_finsetSum {ι S : Type*} [AddCommSemigroup S] (I : Finset ι) (hI : I.Nonempty)
    (f : ι → S) :
    (WithOne.coe (Multiplicative.ofAdd (finsetSum I hI f)) : WithOne (Multiplicative S)) =
      ∏ i ∈ I, (WithOne.coe (Multiplicative.ofAdd (f i)) : WithOne (Multiplicative S)) :=
  WithOne.coe_unone _

private lemma finsetSum_eq_of_coe_eq {ι S : Type*} [AddCommSemigroup S] {I : Finset ι}
    {hI : I.Nonempty} {f : ι → S} {s : S}
    (h : (∏ i ∈ I, (WithOne.coe (Multiplicative.ofAdd (f i)) : WithOne (Multiplicative S))) =
      WithOne.coe (Multiplicative.ofAdd s)) : finsetSum I hI f = s :=
  Multiplicative.ofAdd.injective (WithOne.coe_inj.mp ((coe_finsetSum I hI f).trans h))

@[simp, grind =] theorem finsetSum_singleton {ι S : Type*} [AddCommSemigroup S] (a : ι)
    (f : ι → S) : finsetSum {a} (Finset.singleton_nonempty a) f = f a :=
  finsetSum_eq_of_coe_eq (Finset.prod_singleton _ a)

@[simp] theorem finsetSum_insert {ι S : Type*} [AddCommSemigroup S] [DecidableEq ι] {a : ι}
    {I : Finset ι} (hI : I.Nonempty) (ha : a ∉ I) (f : ι → S) :
    finsetSum (insert a I) (Finset.insert_nonempty a I) f = f a + finsetSum I hI f :=
  finsetSum_eq_of_coe_eq (by
    rw [Finset.prod_insert ha, ← coe_finsetSum I hI f, ← WithOne.coe_mul]; rfl)

@[simp] theorem finsetSum_disjUnion {ι S : Type*} [AddCommSemigroup S] {I J : Finset ι}
    (hI : I.Nonempty) (hJ : J.Nonempty) (hIJ : Disjoint I J) (f : ι → S) :
    finsetSum (I.disjUnion J hIJ) (hI.mono fun _ hx ↦ Finset.mem_disjUnion.mpr (Or.inl hx)) f =
      finsetSum I hI f + finsetSum J hJ f :=
  finsetSum_eq_of_coe_eq (by
    rw [Finset.prod_disjUnion hIJ, ← coe_finsetSum I hI f, ← coe_finsetSum J hJ f,
      ← WithOne.coe_mul]; rfl)

/-- Union formula for disjoint sets for `AddCommSemigroup.finsetSum`. -/
theorem finsetSum_union_of_disjoint {ι S : Type*} [AddCommSemigroup S] [DecidableEq ι]
    {I J : Finset ι} (hI : I.Nonempty) (hJ : J.Nonempty) (hIJ : Disjoint I J) (f : ι → S) :
    finsetSum (I ∪ J) (hI.mono Finset.subset_union_left) f =
      finsetSum I hI f + finsetSum J hJ f :=
  finsetSum_eq_of_coe_eq (by
    rw [Finset.prod_union hIJ, ← coe_finsetSum I hI f, ← coe_finsetSum J hJ f,
      ← WithOne.coe_mul]; rfl)

@[simp] theorem finsetSum_map {ι κ S : Type*} [AddCommSemigroup S] {I : Finset ι} (hI : I.Nonempty)
    (e : ι ↪ κ) (f : κ → S) :
    finsetSum (I.map e) (Finset.map_nonempty.mpr hI) f = finsetSum I hI (f ∘ e) :=
  finsetSum_eq_of_coe_eq (by rw [Finset.prod_map]; exact (coe_finsetSum I hI (f ∘ e)).symm)

/-- Congruence for `AddCommSemigroup.finsetSum`. -/
theorem finsetSum_congr {ι S : Type*} [AddCommSemigroup S] {I J : Finset ι}
    (hI : I.Nonempty) (hJ : J.Nonempty) (hIJ : I = J) {f g : ι → S}
    (hfg : ∀ i ∈ I, f i = g i) : finsetSum I hI f = finsetSum J hJ g := by
  subst hIJ; refine finsetSum_eq_of_coe_eq ?_
  calc (∏ i ∈ I, (WithOne.coe (Multiplicative.ofAdd (f i)) : WithOne (Multiplicative S)))
      = ∏ i ∈ I, (WithOne.coe (Multiplicative.ofAdd (g i)) : WithOne (Multiplicative S)) :=
        Finset.prod_congr rfl fun i hi ↦ congrArg (WithOne.coe ∘ Multiplicative.ofAdd) (hfg i hi)
    _ = WithOne.coe (Multiplicative.ofAdd (finsetSum I hJ g)) := (coe_finsetSum I hJ g).symm

private theorem finsetSum_cons {ι S : Type*} [AddCommSemigroup S] {a : ι} {s : Finset ι}
    (ha : a ∉ s) (hs : s.Nonempty) (f : ι → S) :
    finsetSum (Finset.cons a s ha) (Finset.cons_nonempty ha) f = f a + finsetSum s hs f :=
  finsetSum_eq_of_coe_eq (by
    rw [Finset.prod_cons, ← coe_finsetSum s hs f, ← WithOne.coe_mul]; rfl)

/-- Constant-function evaluation of `AddCommSemigroup.finsetSum`. -/
theorem finsetSum_const {ι S : Type*} [AddCommSemigroup S] (I : Finset ι) (hI : I.Nonempty)
    (x : S) :
    finsetSum I hI (fun _ ↦ x) = AddSemigroup.posNsmul ⟨I.card, Finset.card_pos.mpr hI⟩ x := by
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    let m : ℕ+ := ⟨s.card, Finset.card_pos.mpr hs⟩
    have hcard : (⟨(Finset.cons a s ha).card, Finset.card_pos.mpr (Finset.cons_nonempty ha)⟩ :
        ℕ+) = (1 : ℕ+) + m := PNat.eq (by
      change (Finset.cons a s ha).card = 1 + s.card; rw [Finset.card_cons, Nat.add_comm])
    rw [finsetSum_cons ha hs, ih, hcard, AddSemigroup.posNsmul_add, AddSemigroup.posNsmul_one]

/-- Homomorphism preservation for `AddCommSemigroup.finsetSum`. -/
theorem map_finsetSum {ι S T F : Type*} [AddCommSemigroup S] [AddCommSemigroup T]
    [FunLike F S T] [AddHomClass F S T] (φ : F) (I : Finset ι) (hI : I.Nonempty) (f : ι → S) :
    φ (finsetSum I hI f) = finsetSum I hI (fun i ↦ φ (f i)) := by
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih => rw [finsetSum_cons ha hs, map_add, ih, finsetSum_cons ha hs]

@[simp] theorem finsetSum_eq_sum {ι M : Type*} [AddCommMonoid M] (I : Finset ι) (hI : I.Nonempty)
    (f : ι → M) : finsetSum I hI f = ∑ i ∈ I, f i := by
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih => rw [finsetSum_cons ha hs, Finset.sum_cons, ih]
end FinsetSum

section SequencesAndConstants
/-- Predicate asserting that `z : S` is a two-sided additive identity element of `S`. -/
def IsId {S : Type*} [AddSemigroup S] (z : S) : Prop := ∀ x : S, z + x = x ∧ x + z = x

lemma isId_def {S : Type*} [AddSemigroup S] (z : S) :
    IsId z = ∀ x : S, z + x = x ∧ x + z = x := rfl

@[simp, grind =] theorem isId_iff {S : Type*} [AddSemigroup S] {z : S} :
    IsId z ↔ ∀ x : S, z + x = x ∧ x + z = x := Iff.rfl

/-- Uniqueness of an additive identity element. -/
theorem IsId.eq {S : Type*} [AddSemigroup S] {z₁ z₂ : S} (h₁ : IsId z₁) (h₂ : IsId z₂) :
    z₁ = z₂ := (h₂ z₁).2.symm.trans (h₁ z₂).1

/-- In any `AddMonoid M`, `0` satisfies `IsId`. -/
theorem isId_zero (M : Type*) [AddMonoid M] : IsId (0 : M) := fun x ↦ ⟨zero_add x, add_zero x⟩

/-- In any `AddMonoid M`, `IsId z ↔ z = 0`. -/
theorem isId_iff_eq_zero {M : Type*} [AddMonoid M] {z : M} : IsId z ↔ z = 0 :=
  ⟨fun hz ↦ hz.eq (isId_zero M), fun h ↦ h ▸ isId_zero M⟩

/-- A sequence `T : Fin n → S` is *additively reducible* if `0 < n` and either some nonempty
proper subsequence has the same sum as `T`, or `S` has an identity equal to the sum of `T`. -/
def IsAddReducible {S : Type*} [AddCommSemigroup S] {n : ℕ} (T : Fin n → S) : Prop :=
  ∃ hpos : 0 < n,
    (∃ I : Finset (Fin n), ∃ hI : I.Nonempty, I ≠ Finset.univ ∧
      finsetSum I hI T = finsetSum Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos⟩⟩) T) ∨
    (∃ z : S, IsId z ∧ finsetSum Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos⟩⟩) T = z)

lemma isAddReducible_def {S : Type*} [AddCommSemigroup S] {n : ℕ} (T : Fin n → S) :
    IsAddReducible T =
      (∃ hpos : 0 < n,
        (∃ I : Finset (Fin n), ∃ hI : I.Nonempty, I ≠ Finset.univ ∧
          finsetSum I hI T =
            finsetSum Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos⟩⟩) T) ∨
        (∃ z : S, IsId z ∧
          finsetSum Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos⟩⟩) T = z)) := rfl

@[grind =] theorem isAddReducible_iff {S : Type*} [AddCommSemigroup S] {n : ℕ} {T : Fin n → S} :
    IsAddReducible T ↔
      ∃ hpos : 0 < n,
        (∃ I : Finset (Fin n), ∃ hI : I.Nonempty, I ≠ Finset.univ ∧
          finsetSum I hI T =
            finsetSum Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos⟩⟩) T) ∨
        (∃ z : S, IsId z ∧
          finsetSum Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos⟩⟩) T = z) := Iff.rfl

@[simp] theorem not_isAddReducible_zero {S : Type*} [AddCommSemigroup S] (T : Fin 0 → S) :
    ¬ IsAddReducible T := fun ⟨hpos, _⟩ ↦ Nat.lt_irrefl 0 hpos

/-- Characterization of `IsAddReducible` in any `AddCommMonoid M`. -/
theorem isAddReducible_of_addCommMonoid_iff {M : Type*} [AddCommMonoid M] {n : ℕ}
    {T : Fin n → M} :
    IsAddReducible T ↔ 0 < n ∧
      ((∃ I : Finset (Fin n), I.Nonempty ∧ I ≠ Finset.univ ∧ ∑ i ∈ I, T i = ∑ i, T i) ∨
        ∑ i, T i = 0) := by
  rw [isAddReducible_iff]
  refine ⟨fun ⟨hpos, h⟩ ↦ ⟨hpos, h.elim (fun ⟨I, hI, hne, heq⟩ ↦ Or.inl ⟨I, hI, hne, by
      simpa [finsetSum_eq_sum] using heq⟩) fun ⟨z, hz, heq⟩ ↦ Or.inr (by
      rw [finsetSum_eq_sum] at heq; exact heq.trans (isId_iff_eq_zero.mp hz))⟩,
    fun ⟨hpos, h⟩ ↦ ⟨hpos, h.elim (fun ⟨I, hI, hne, heq⟩ ↦ Or.inl ⟨I, hI, hne, by
      simpa [finsetSum_eq_sum] using heq⟩) fun h0 ↦ Or.inr ⟨0, isId_zero M, by
      simpa [finsetSum_eq_sum] using h0⟩⟩⟩

private lemma sdiff_nonempty_of_ne_univ {n : ℕ} {I : Finset (Fin n)} (h : I ≠ Finset.univ) :
    (Finset.univ \ I).Nonempty := Finset.ne_empty_iff_nonempty.mp fun he ↦
  h (Finset.eq_univ_of_forall fun i ↦ (Finset.sdiff_eq_empty_iff_subset.mp he) (Finset.mem_univ i))

/-- In any `AddCommGroup G`, `IsAddReducible T ↔ 0 < n ∧ ¬ AddCommMonoid.IsZeroSumFree T`. -/
theorem isAddReducible_of_addCommGroup_iff {G : Type*} [AddCommGroup G] {n : ℕ}
    {T : Fin n → G} :
    IsAddReducible T ↔ 0 < n ∧ ¬ AddCommMonoid.IsZeroSumFree T := by
  rw [isAddReducible_of_addCommMonoid_iff, AddCommMonoid.not_isZeroSumFree_iff]
  refine and_congr_right fun hpos ↦ ⟨?_, ?_⟩
  · rintro (⟨I, _, hne, heq⟩ | h0)
    · have hsum : ∑ j ∈ Finset.univ \ I, T j + ∑ i ∈ I, T i = ∑ i, T i :=
        Finset.sum_sdiff (Finset.subset_univ I)
      rw [heq] at hsum
      exact ⟨_, sdiff_nonempty_of_ne_univ hne, add_right_cancel (hsum.trans (zero_add _).symm)⟩
    · exact ⟨Finset.univ, univ_nonempty_of_pos hpos, h0⟩
  · rintro ⟨J, hJne, hJsum⟩
    by_cases hJu : J = Finset.univ
    · exact Or.inr (hJu ▸ hJsum)
    · have hIne_u : Finset.univ \ J ≠ Finset.univ := fun heq ↦
        let ⟨j, hj⟩ := hJne; (Finset.mem_sdiff.mp (heq ▸ Finset.mem_univ j)).2 hj
      have hsum : ∑ i ∈ Finset.univ \ J, T i + ∑ j ∈ J, T j = ∑ i, T i :=
        Finset.sum_sdiff (Finset.subset_univ J)
      rw [hJsum, add_zero] at hsum
      exact Or.inl ⟨Finset.univ \ J, sdiff_nonempty_of_ne_univ hJu, hIne_u, hsum⟩

/-- Monotonicity of `IsAddReducible` under injective index embeddings. -/
theorem IsAddReducible.of_comp_injective {S : Type*} [AddCommSemigroup S] {m n : ℕ}
    {T : Fin n → S} {f : Fin m → Fin n} (hf : Function.Injective f)
    (hred : IsAddReducible (T ∘ f)) : IsAddReducible T := by
  classical
  obtain ⟨hm_pos, hcase⟩ := hred
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (f ⟨0, hm_pos⟩).isLt
  refine ⟨hn_pos, ?_⟩
  let emb : Fin m ↪ Fin n := ⟨f, hf⟩
  let I₂ := Finset.univ.map emb; let R := Finset.univ \ I₂
  have hI₂_ne : I₂.Nonempty := Finset.map_nonempty.mpr (univ_nonempty_of_pos hm_pos)
  have hdisj₂ : Disjoint I₂ R := disjoint_sdiff_self_right
  have hunion₂ : I₂ ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I₂)
  have hsum₂ : finsetSum I₂ hI₂_ne T =
      finsetSum Finset.univ (univ_nonempty_of_pos hm_pos) (T ∘ f) := finsetSum_map _ emb T
  rcases hcase with ⟨I, hI, hIne_u, hIeq⟩ | ⟨z, hz, hzeq⟩
  · let I₁ := I.map emb; have hI₁_ne : I₁.Nonempty := Finset.map_nonempty.mpr hI
    have hdisj₁ : Disjoint I₁ R := Finset.disjoint_left.mpr fun x hx₁ hxR ↦
      (Finset.mem_sdiff.mp hxR).2 (Finset.mem_map.mpr
        (let ⟨i, _, hi⟩ := Finset.mem_map.mp hx₁; ⟨i, Finset.mem_univ i, hi⟩))
    have hJ_ne_u : I₁ ∪ R ≠ Finset.univ := fun heq ↦ by
      have : ∃ k : Fin m, k ∉ I := by by_contra! hall; exact hIne_u (Finset.eq_univ_of_forall hall)
      obtain ⟨k, hk⟩ := this
      rcases Finset.mem_union.mp (heq ▸ Finset.mem_univ (f k)) with h1 | hR
      · obtain ⟨j, hjI, hj_eq⟩ := Finset.mem_map.mp h1; exact hk (hf hj_eq ▸ hjI)
      · exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    refine Or.inl ⟨I₁ ∪ R, hI₁_ne.mono Finset.subset_union_left, hJ_ne_u, ?_⟩
    have hsum₁ : finsetSum I₁ hI₁_ne T = finsetSum I hI (T ∘ f) := finsetSum_map hI emb T
    by_cases hR : R = ∅
    · simp only [hR, Finset.union_empty]; rw [hsum₁, hIeq, ← hsum₂]
      exact finsetSum_congr hI₂_ne (univ_nonempty_of_pos hn_pos)
        (by rw [← hunion₂, hR, Finset.union_empty]) fun _ _ ↦ rfl
    · have hR_ne := Finset.ne_empty_iff_nonempty.mp hR
      rw [finsetSum_union_of_disjoint hI₁_ne hR_ne hdisj₁, hsum₁, hIeq, ← hsum₂,
        ← finsetSum_union_of_disjoint hI₂_ne hR_ne hdisj₂]
      exact finsetSum_congr _ (univ_nonempty_of_pos hn_pos) hunion₂ fun _ _ ↦ rfl
  · by_cases hR : R = ∅
    · refine Or.inr ⟨z, hz, ?_⟩; rw [← hzeq, ← hsum₂]
      exact finsetSum_congr (univ_nonempty_of_pos hn_pos) hI₂_ne
        (by rw [← hunion₂, hR, Finset.union_empty]) fun _ _ ↦ rfl
    · have hR_ne := Finset.ne_empty_iff_nonempty.mp hR
      have hR_ne_u : R ≠ Finset.univ := fun heq ↦
        (Finset.mem_sdiff.mp (heq ▸ Finset.mem_univ (f ⟨0, hm_pos⟩))).2
          (Finset.mem_map.mpr ⟨(⟨0, hm_pos⟩ : Fin m), Finset.mem_univ _, rfl⟩)
      refine Or.inl ⟨R, hR_ne, hR_ne_u, ?_⟩
      have htot : finsetSum Finset.univ (univ_nonempty_of_pos hn_pos) T =
          finsetSum I₂ hI₂_ne T + finsetSum R hR_ne T := by
        rw [← finsetSum_union_of_disjoint hI₂_ne hR_ne hdisj₂]
        exact finsetSum_congr (univ_nonempty_of_pos hn_pos) _ hunion₂.symm fun _ _ ↦ rfl
      rw [htot, hsum₂, hzeq, (hz _).1]

/-- The Davenport constant $D(S) \in \mathbb{N} \cup \{\infty\}$ of a commutative additive
semigroup `S`. -/
noncomputable def davenportConstant (S : Type*) [AddCommSemigroup S] : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ m : ℕ, d = m ∧ ∀ n : ℕ, m ≤ n → ∀ T : Fin n → S, IsAddReducible T}

lemma davenportConstant_def (S : Type*) [AddCommSemigroup S] :
    davenportConstant S =
      sInf {d : ℕ∞ | ∃ m : ℕ, d = m ∧ ∀ n : ℕ, m ≤ n → ∀ T : Fin n → S, IsAddReducible T} := rfl

/-- Every commutative additive semigroup satisfies $1 \le D(S)$. -/
theorem one_le_davenportConstant (S : Type*) [AddCommSemigroup S] : 1 ≤ davenportConstant S := by
  rw [davenportConstant_def]; refine le_sInf ?_; rintro d ⟨m, rfl, hm⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact False.elim (not_isAddReducible_zero Fin.elim0 (hm 0 le_rfl Fin.elim0))
  · exact Nat.cast_le.mpr hm_pos

@[simp] theorem davenportConstant_eq_one_of_isEmpty (S : Type*) [AddCommSemigroup S] [IsEmpty S] :
    davenportConstant S = 1 :=
  le_antisymm (sInf_le ⟨1, rfl, fun _ _ T ↦ False.elim (IsEmpty.false (T ⟨0, by omega⟩))⟩)
    (one_le_davenportConstant S)

/-- Every sequence of length $n \ge D(S)$ is additively reducible. -/
theorem isAddReducible_of_davenportConstant_le {S : Type*} [AddCommSemigroup S] {n : ℕ}
    (hn : davenportConstant S ≤ n) (T : Fin n → S) : IsAddReducible T := by
  classical
  let A : Set ℕ := {m : ℕ | ∀ k : ℕ, m ≤ k → ∀ U : Fin k → S, IsAddReducible U}
  have hAne : A.Nonempty := by
    by_contra hE; rw [Set.not_nonempty_iff_eq_empty] at hE
    have hset : {d : ℕ∞ | ∃ m : ℕ, d = m ∧ ∀ k : ℕ, m ≤ k → ∀ U : Fin k → S, IsAddReducible U} =
        ∅ := by
      ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨m, _, hm⟩; exact Set.eq_empty_iff_forall_notMem.mp hE m hm
    have htop : davenportConstant S = ⊤ := by rw [davenportConstant_def, hset, sInf_empty]
    rw [htop] at hn; exact ENat.natCast_ne_top n (top_unique hn)
  have hm_mem := Nat.find_spec hAne
  have hle : davenportConstant S = (Nat.find hAne : ℕ∞) :=
    le_antisymm (sInf_le ⟨Nat.find hAne, rfl, hm_mem⟩)
      (le_sInf fun d ⟨m, hd, hm⟩ ↦ hd ▸ Nat.cast_le.mpr (Nat.find_min' hAne hm))
  rw [hle, Nat.cast_le] at hn; exact hm_mem n hn T

/-- $D(S) \le m$ iff every sequence of length $m$ over $S$ is additively reducible. -/
theorem davenportConstant_le_iff {S : Type*} [AddCommSemigroup S] {m : ℕ} :
    davenportConstant S ≤ m ↔ ∀ T : Fin m → S, IsAddReducible T :=
  ⟨fun hm T ↦ isAddReducible_of_davenportConstant_le hm T, fun hm ↦
    sInf_le ⟨m, rfl, fun _ hmn T ↦
      (hm (T ∘ Fin.castLE hmn)).of_comp_injective (Fin.castLE_injective hmn)⟩⟩

/-- $m < D(S)$ iff $m = 0$ or there exists an additively irreducible sequence of length $m$. -/
theorem lt_davenportConstant_iff {S : Type*} [AddCommSemigroup S] {m : ℕ} :
    (m : ℕ∞) < davenportConstant S ↔ m = 0 ∨ ∃ T : Fin m → S, ¬ IsAddReducible T := by
  rw [← not_le, davenportConstant_le_iff]; push Not
  refine ⟨fun ⟨T, hT⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | _
    exacts [Or.inl rfl, Or.inr ⟨T, hT⟩]
  · rcases h with rfl | h
    exacts [⟨Fin.elim0, not_isAddReducible_zero Fin.elim0⟩, h]

/-- Agreement of `AddCommSemigroup.davenportConstant` with `AddCommGroup.davenportConstant` on
finite additive abelian groups. -/
theorem davenportConstant_eq_addCommGroup (G : Type*) [AddCommGroup G] [Finite G] :
    davenportConstant G = (AddCommGroup.davenportConstant G : ℕ∞) := by
  refine le_antisymm (davenportConstant_le_iff.mpr fun T ↦ (isAddReducible_of_addCommGroup_iff.mpr
    ⟨AddCommGroup.davenportConstant_pos G,
      AddCommGroup.not_isZeroSumFree_of_davenportConstant_le le_rfl T⟩))
    (le_sInf fun d ⟨m, hd, hm⟩ ↦ ?_)
  rw [hd, Nat.cast_le]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact False.elim (not_isAddReducible_zero Fin.elim0 (hm 0 le_rfl Fin.elim0))
  · rw [AddCommGroup.davenportConstant_le_iff hm_pos]
    exact fun g ↦ ((isAddReducible_of_addCommGroup_iff).mp (hm m le_rfl g)).2

/-- Prefix-sum pigeonhole bound: $D(S) \le |S| + 1$ for any finite commutative semigroup $S$. -/
theorem davenportConstant_le_card_add_one (S : Type*) [AddCommSemigroup S] [Finite S] :
    davenportConstant S ≤ Nat.card S + 1 := by
  have : Fintype S := Fintype.ofFinite S
  rw [← Nat.cast_one, ← Nat.cast_add, davenportConstant_le_iff]; intro T
  have hpos : 0 < Nat.card S + 1 := Nat.succ_pos _; refine ⟨hpos, Or.inl ?_⟩
  let pref : Fin (Nat.card S + 1) → S := fun k ↦
    finsetSum (Finset.univ.filter (fun i : Fin (Nat.card S + 1) ↦ i ≤ k))
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩ T
  have hcard : Fintype.card S < Fintype.card (Fin (Nat.card S + 1)) := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_fin]; exact Nat.lt_succ_self _
  obtain ⟨a, b, hab, hpref⟩ := Fintype.exists_ne_map_eq_of_card_lt pref hcard
  suffices ∀ j k : Fin (Nat.card S + 1), j < k → pref j = pref k →
      ∃ I : Finset (Fin (Nat.card S + 1)), ∃ hI : I.Nonempty, I ≠ Finset.univ ∧
        finsetSum I hI T = finsetSum Finset.univ (univ_nonempty_of_pos hpos) T by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    exacts [this a b hlt hpref, (hab rfl).elim, this b a hgt hpref.symm]
  intro j k hjk hjk_eq
  let A := Finset.univ.filter (fun i : Fin (Nat.card S + 1) ↦ i ≤ j)
  let B := Finset.univ.filter (fun i : Fin (Nat.card S + 1) ↦ i ≤ k)
  let R := Finset.univ.filter (fun i : Fin (Nat.card S + 1) ↦ k < i)
  have hAne : A.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩⟩
  have hBne : B.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩
  have hdisjAR : Disjoint A R := Finset.disjoint_left.mpr fun i hiA hiR ↦ by
    simp only [A, R, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiR
    exact absurd (hiR.trans_le hiA) (not_lt.mpr hjk.le)
  have hdisjBR : Disjoint B R := Finset.disjoint_left.mpr fun i hiB hiR ↦ by
    simp only [B, R, Finset.mem_filter, Finset.mem_univ, true_and] at hiB hiR
    exact absurd hiB (not_le.mpr hiR)
  have hunionBR : B ∪ R = Finset.univ := by
    ext i; simp only [B, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; exact le_or_gt i k
  have hI_ne_u : A ∪ R ≠ Finset.univ := fun heq ↦ by
    rcases Finset.mem_union.mp (heq ▸ Finset.mem_univ k) with hA | hR
    · exact absurd hjk (not_lt.mpr (Finset.mem_filter.mp hA).2)
    · exact lt_irrefl k (Finset.mem_filter.mp hR).2
  refine ⟨A ∪ R, hAne.mono Finset.subset_union_left, hI_ne_u, ?_⟩
  by_cases hR : R = ∅
  · simp only [hR, Finset.union_empty]
    rw [show finsetSum A hAne T = finsetSum B hBne T from hjk_eq]
    exact finsetSum_congr hBne (univ_nonempty_of_pos hpos)
      (by rw [← hunionBR, hR, Finset.union_empty]) fun _ _ ↦ rfl
  · have hRne := Finset.ne_empty_iff_nonempty.mp hR
    rw [finsetSum_union_of_disjoint hAne hRne hdisjAR,
      show finsetSum A hAne T = finsetSum B hBne T from hjk_eq,
      ← finsetSum_union_of_disjoint hBne hRne hdisjBR]
    exact finsetSum_congr _ (univ_nonempty_of_pos hpos) hunionBR fun _ _ ↦ rfl

/-- Every finite commutative additive semigroup has finite Davenport constant. -/
theorem davenportConstant_lt_top_of_finite (S : Type*) [AddCommSemigroup S] [Finite S] :
    davenportConstant S < ⊤ :=
  lt_of_le_of_lt (davenportConstant_le_card_add_one S) (WithTop.coe_lt_top _)

/-- Relative Davenport constant $D_a(S) \in \mathbb{N} \cup \{\infty\}$ at $a \in S$. -/
noncomputable def relDavenportConstant (S : Type*) [AddCommSemigroup S] (a : S) : ℕ∞ :=
  sSup {n : ℕ∞ | ∃ m : ℕ, n = m ∧ (m = 0 ∨ ∃ (hm : 0 < m) (T : Fin m → S),
    ¬ IsAddReducible T ∧
      finsetSum Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) T = a)}

lemma relDavenportConstant_def (S : Type*) [AddCommSemigroup S] (a : S) :
    relDavenportConstant S a = sSup {n : ℕ∞ | ∃ m : ℕ, n = m ∧
      (m = 0 ∨ ∃ (hm : 0 < m) (T : Fin m → S),
        ¬ IsAddReducible T ∧
          finsetSum Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) T = a)} := rfl

/-- At an identity element $z$, `relDavenportConstant S z = 0`. -/
theorem relDavenportConstant_eq_zero_of_isId {S : Type*} [AddCommSemigroup S] {z : S}
    (hz : IsId z) : relDavenportConstant S z = 0 := by
  rw [relDavenportConstant_def]
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨0, rfl, Or.inl rfl⟩)
  rintro n ⟨m, rfl, rfl | ⟨hm, T, hT, hsum⟩⟩
  · exact le_rfl
  · exact False.elim (hT ⟨hm, Or.inr ⟨z, hz, hsum⟩⟩)

/-- Upper bound `relDavenportConstant S a + 1 ≤ davenportConstant S` for every $a \in S$. -/
theorem relDavenportConstant_add_one_le_davenportConstant {S : Type*} [AddCommSemigroup S]
    (a : S) : relDavenportConstant S a + 1 ≤ davenportConstant S := by
  by_cases htop : davenportConstant S = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp htop
    have hd_pos : 1 ≤ d := Nat.cast_le.mp (hd ▸ one_le_davenportConstant S)
    have hrel_le : relDavenportConstant S a ≤ ((d - 1 : ℕ) : ℕ∞) := by
      rw [relDavenportConstant_def]; refine sSup_le ?_
      rintro n ⟨m, rfl, rfl | ⟨_, T, hT, _⟩⟩
      · exact Nat.cast_le.mpr (Nat.zero_le _)
      · have hlt := lt_davenportConstant_iff.mpr (Or.inr ⟨T, hT⟩)
        rw [← hd, Nat.cast_lt] at hlt; exact Nat.cast_le.mpr (by omega)
    calc relDavenportConstant S a + 1 ≤ ((d - 1 : ℕ) : ℕ∞) + 1 := add_le_add hrel_le le_rfl
      _ = ((d : ℕ) : ℕ∞) := by exact_mod_cast Nat.sub_add_cancel hd_pos
      _ = davenportConstant S := hd

/-- Formula $D(S) = 1 + \sup_{a \in S} D_a(S)$ (Wang 2017, Proposition 2.1). -/
theorem davenportConstant_eq_one_add_iSup_rel (S : Type*) [AddCommSemigroup S] :
    davenportConstant S = 1 + ⨆ a : S, relDavenportConstant S a := by
  refine le_antisymm ?_ ?_
  · by_cases htop : (⨆ a : S, relDavenportConstant S a) = ⊤
    · rw [htop, add_top]; exact le_top
    · obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hM, ← Nat.cast_one, ← Nat.cast_add, davenportConstant_le_iff]; intro T; by_contra hT
      let a := finsetSum Finset.univ (univ_nonempty_of_pos (Nat.add_pos_left Nat.zero_lt_one M)) T
      have hle : ((1 + M : ℕ) : ℕ∞) ≤ relDavenportConstant S a := by
        rw [relDavenportConstant_def]
        exact le_sSup ⟨1 + M, rfl, Or.inr ⟨Nat.add_pos_left Nat.zero_lt_one M, T, hT, rfl⟩⟩
      have := Nat.cast_le.mp (hle.trans (hM ▸ le_iSup (relDavenportConstant S) a)); omega
  · by_cases htop : davenportConstant S = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp htop
      have hd_pos : 1 ≤ d := Nat.cast_le.mp (hd ▸ one_le_davenportConstant S)
      have hsup : (⨆ a : S, relDavenportConstant S a) ≤ ((d - 1 : ℕ) : ℕ∞) := iSup_le fun a ↦ by
        have h1 := relDavenportConstant_add_one_le_davenportConstant a; rw [← hd] at h1
        rcases eq_or_ne (relDavenportConstant S a) ⊤ with ha_top | ha_ne
        · rw [ha_top, top_add] at h1; exact False.elim (ENat.natCast_ne_top d (top_unique h1))
        · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp ha_ne
          rw [← hk, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_le] at h1
          rw [← hk, Nat.cast_le]; omega
      calc 1 + ⨆ a : S, relDavenportConstant S a ≤ 1 + ((d - 1 : ℕ) : ℕ∞) :=
            add_le_add le_rfl hsup
        _ = (d : ℕ∞) := by exact_mod_cast (by omega : 1 + (d - 1) = d)
        _ = davenportConstant S := hd

/-- Finiteness characterization of Davenport's constant (Wang 2017, Proposition 2.1):
$D(S) < \infty \iff \exists M \in \mathbb{N},\, \forall a \in S,\, D_a(S) \le M$. -/
theorem davenportConstant_lt_top_iff_bddAbove_rel (S : Type*) [AddCommSemigroup S] :
    davenportConstant S < ⊤ ↔ ∃ M : ℕ, ∀ a : S, relDavenportConstant S a ≤ M := by
  rw [davenportConstant_eq_one_add_iSup_rel]
  refine ⟨fun h ↦ ?_, fun ⟨M, hM⟩ ↦
    lt_of_le_of_lt (add_le_add le_rfl (iSup_le hM)) (WithTop.coe_lt_top (1 + M))⟩
  have hsup : (⨆ a : S, relDavenportConstant S a) < ⊤ := by
    by_contra hge; rw [not_lt, top_le_iff] at hge; rw [hge, add_top] at h; exact lt_irrefl ⊤ h
  obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.mp hsup.ne
  exact ⟨M, fun a ↦ hM ▸ le_iSup (relDavenportConstant S) a⟩

/-- A finite sequence `T : Fin n → S` is *idempotent-sum-free* if no nonempty subsequence has
an idempotent sum. -/
def IsIdempotentSumFree {S : Type*} [AddCommSemigroup S] {n : ℕ} (T : Fin n → S) : Prop :=
  ∀ I : Finset (Fin n), ∀ hI : I.Nonempty,
    ¬ IsIdempotentElem (Multiplicative.ofAdd (finsetSum I hI T))

lemma isIdempotentSumFree_def {S : Type*} [AddCommSemigroup S] {n : ℕ} (T : Fin n → S) :
    IsIdempotentSumFree T = ∀ I : Finset (Fin n), ∀ hI : I.Nonempty,
      ¬ IsIdempotentElem (Multiplicative.ofAdd (finsetSum I hI T)) := rfl

@[grind =] theorem isIdempotentSumFree_iff {S : Type*} [AddCommSemigroup S] {n : ℕ}
    {T : Fin n → S} : IsIdempotentSumFree T ↔ ∀ I : Finset (Fin n), ∀ hI : I.Nonempty,
      ¬ IsIdempotentElem (Multiplicative.ofAdd (finsetSum I hI T)) := Iff.rfl

@[simp] theorem isIdempotentSumFree_zero {S : Type*} [AddCommSemigroup S] (T : Fin 0 → S) :
    IsIdempotentSumFree T := fun _ ⟨i, _⟩ ↦ i.elim0

@[simp] theorem isIdempotentSumFree_one_iff {S : Type*} [AddCommSemigroup S] {T : Fin 1 → S} :
    IsIdempotentSumFree T ↔ ¬ IsIdempotentElem (Multiplicative.ofAdd (T 0)) := by
  refine ⟨fun h ↦ by simpa using h {0} (Finset.singleton_nonempty 0), fun h I ⟨j, hj⟩ ↦ ?_⟩
  rw [Fin.eq_zero j] at hj
  have hI0 : I = {0} := by ext i; simp [Fin.eq_zero i, hj]
  subst hI0; simpa using h

/-- In any `AddCommGroup G`, idempotent-sum-freeness coincides with zero-sum-freeness. -/
theorem isIdempotentSumFree_of_addCommGroup_iff {G : Type*} [AddCommGroup G] {n : ℕ}
    {T : Fin n → G} : IsIdempotentSumFree T ↔ AddCommMonoid.IsZeroSumFree T := by
  simp only [isIdempotentSumFree_iff, AddCommMonoid.isZeroSumFree_iff, finsetSum_eq_sum]
  refine ⟨fun h I hI h0 ↦ h I hI (by rw [h0, ofAdd_zero]; exact IsIdempotentElem.one),
    fun h I hI hid ↦ h I hI ?_⟩
  have hsum : (∑ i ∈ I, T i) + (∑ i ∈ I, T i) = ∑ i ∈ I, T i := hid.eq
  exact add_right_cancel (hsum.trans (zero_add _).symm)

/-- The Erdős–Burgess constant $I(S) \in \mathbb{N} \cup \{\infty\}$. -/
noncomputable def erdosBurgessConstant (S : Type*) [AddCommSemigroup S] : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ m : ℕ, d = m ∧ 0 < m ∧ ∀ T : Fin m → S, ¬ IsIdempotentSumFree T}

lemma erdosBurgessConstant_def (S : Type*) [AddCommSemigroup S] :
    erdosBurgessConstant S =
      sInf {d : ℕ∞ | ∃ m : ℕ, d = m ∧ 0 < m ∧ ∀ T : Fin m → S, ¬ IsIdempotentSumFree T} := rfl

/-- Every commutative additive semigroup satisfies $1 \le I(S)$. -/
theorem one_le_erdosBurgessConstant (S : Type*) [AddCommSemigroup S] :
    1 ≤ erdosBurgessConstant S := by
  rw [erdosBurgessConstant_def]
  exact le_sInf fun d ⟨m, hm_eq, hm_pos, _⟩ ↦ hm_eq ▸ Nat.cast_le.mpr hm_pos

/-- On any finite additive abelian group $G$, $I(G) = D(G)$. -/
theorem erdosBurgessConstant_eq_davenportConstant (G : Type*) [AddCommGroup G] [Finite G] :
    erdosBurgessConstant G = davenportConstant G := by
  rw [erdosBurgessConstant_def, davenportConstant_eq_addCommGroup]
  refine le_antisymm (sInf_le ⟨AddCommGroup.davenportConstant G, rfl,
    AddCommGroup.davenportConstant_pos G, fun T hT ↦
      AddCommGroup.not_isZeroSumFree_of_davenportConstant_le le_rfl T
        (isIdempotentSumFree_of_addCommGroup_iff.mp hT)⟩) (le_sInf ?_)
  rintro d ⟨m, rfl, hm_pos, hm⟩
  rw [Nat.cast_le, AddCommGroup.davenportConstant_le_iff hm_pos]
  exact fun T hT ↦ hm T (isIdempotentSumFree_of_addCommGroup_iff.mpr hT)
end SequencesAndConstants

/-! ### 4. Archimedean and Clifford Characterizations -/

section ArchimedeanAndClifford
/-- A commutative additive semigroup $S$ is *Archimedean* if for all $a, b \in S$ there exist
$n \in \mathbb{N}_+$ and $t \in S$ such that $n \cdot a = t + b$. -/
def IsArchimedean (S : Type*) [AddCommSemigroup S] : Prop :=
  ∀ a b : S, ∃ n : ℕ+, ∃ t : S, AddSemigroup.posNsmul n a = t + b

lemma isArchimedean_def (S : Type*) [AddCommSemigroup S] :
    IsArchimedean S = ∀ a b : S, ∃ n : ℕ+, ∃ t : S, AddSemigroup.posNsmul n a = t + b := rfl

@[simp, grind =] theorem isArchimedean_iff {S : Type*} [AddCommSemigroup S] :
    IsArchimedean S ↔ ∀ a b : S, ∃ n : ℕ+, ∃ t : S, AddSemigroup.posNsmul n a = t + b := Iff.rfl

/-- An Archimedean commutative semigroup contains at most one idempotent element. -/
theorem IsArchimedean.subsingleton_idempotent {S : Type*} [AddCommSemigroup S]
    (hA : IsArchimedean S) {e₁ e₂ : S} (he₁ : IsIdempotentElem (Multiplicative.ofAdd e₁))
    (he₂ : IsIdempotentElem (Multiplicative.ofAdd e₂)) : e₁ = e₂ := by
  obtain ⟨n₁, t₁, h₁⟩ := hA e₁ e₂; obtain ⟨n₂, t₂, h₂⟩ := hA e₂ e₁
  rw [AddSemigroup.posNsmul_eq_of_isIdempotentElem he₁] at h₁
  rw [AddSemigroup.posNsmul_eq_of_isIdempotentElem he₂] at h₂
  have h12 : e₁ + e₂ = e₁ := by rw [h₁, add_assoc, show e₂ + e₂ = e₂ from he₂.eq]
  have h21 : e₂ + e₁ = e₂ := by rw [h₂, add_assoc, show e₁ + e₁ = e₁ from he₁.eq]
  exact h12.symm.trans ((add_comm e₁ e₂).trans h21)

/-- A finite nonempty commutative additive semigroup is Archimedean iff it has a unique
idempotent. -/
theorem isArchimedean_iff_existsUnique_isIdempotentElem (S : Type*) [AddCommSemigroup S]
    [Finite S] [Nonempty S] :
    IsArchimedean S ↔ ∃! e : S, IsIdempotentElem (Multiplicative.ofAdd e) := by
  have : Finite (Multiplicative S) := Finite.of_equiv S Multiplicative.ofAdd
  have hP : Semigroup.IsPeriodic (Multiplicative S) := Semigroup.IsPeriodic.of_finite _
  refine ⟨fun hA ↦ ?_, fun ⟨e, _, he_uniq⟩ a b ↦ ?_⟩
  · obtain ⟨a⟩ := ‹Nonempty S›
    exact ⟨AddSemigroup.idemp hP a, AddSemigroup.isIdempotentElem_idemp hP a,
      fun e he ↦ hA.subsingleton_idempotent he (AddSemigroup.isIdempotentElem_idemp hP a)⟩
  · have ha := he_uniq _ (AddSemigroup.isIdempotentElem_idemp hP a)
    have hb := he_uniq _ (AddSemigroup.isIdempotentElem_idemp hP b)
    let ρ := AddSemigroup.idempExp hP b
    have hρ2 : 1 < 2 * (ρ : ℕ) := by have := ρ.pos; omega
    let r : ℕ+ := ⟨2 * (ρ : ℕ) - 1, Nat.sub_pos_of_lt hρ2⟩
    have hsum_r : r + 1 = ρ + ρ := PNat.eq (by
      rw [PNat.add_coe, PNat.add_coe, PNat.one_coe]; change 2 * (ρ : ℕ) - 1 + 1 = _; omega)
    refine ⟨AddSemigroup.idempExp hP a, AddSemigroup.posNsmul r b, ?_⟩
    calc AddSemigroup.posNsmul (AddSemigroup.idempExp hP a) a
        = AddSemigroup.idemp hP a := rfl
      _ = AddSemigroup.idemp hP b := ha.trans hb.symm
      _ = AddSemigroup.idemp hP b + AddSemigroup.idemp hP b :=
          (AddSemigroup.idemp_add_self hP b).symm
      _ = AddSemigroup.posNsmul (ρ + ρ) b := by rw [AddSemigroup.posNsmul_add]; rfl
      _ = AddSemigroup.posNsmul (r + 1) b := by rw [← hsum_r]
      _ = AddSemigroup.posNsmul r b + b := AddSemigroup.posNsmul_succ r b

/-- A commutative semigroup is regular (`Semigroup.IsRegular`) iff every element belongs to a
subgroup of $S$ (`Semigroup.MemSubgroup`). -/
theorem isRegular_iff_forall_memSubgroup (S : Type*) [AddCommSemigroup S] :
    Semigroup.IsRegular (Multiplicative S) ↔
      ∀ x : S, Semigroup.MemSubgroup (Multiplicative.ofAdd x) := by
  refine ⟨fun hReg a ↦ ?_, fun hMem x ↦ ?_⟩
  · obtain ⟨a', ha'⟩ := hReg (Multiplicative.ofAdd a)
    let a₀ : S := Multiplicative.toAdd a'; have ha₀ : a + a₀ + a = a := ha'
    have he_idem : IsIdempotentElem (Multiplicative.ofAdd (a + a₀)) := by
      change (a + a₀) + (a + a₀) = a + a₀
      calc (a + a₀) + (a + a₀) = (a + a₀ + a) + a₀ := by ac_rfl
        _ = a + a₀ := by rw [ha₀]
    have hcoe : ∀ u v : S,
        (WithOne.coe (Multiplicative.ofAdd u) : WithOne (Multiplicative S)) *
          WithOne.coe (Multiplicative.ofAdd v) =
          WithOne.coe (Multiplicative.ofAdd (u + v)) := fun u v ↦ (WithOne.coe_mul _ _).symm
    exact Semigroup.memSubgroup_iff_exists_idempotent_greenH.mpr ⟨Multiplicative.ofAdd (a + a₀),
      ⟨⟨⟨(Multiplicative.ofAdd a : Multiplicative S), by rw [hcoe, add_comm, ha₀]⟩,
        ⟨(Multiplicative.ofAdd a₀ : Multiplicative S), by rw [hcoe, add_comm]⟩⟩,
       ⟨⟨(Multiplicative.ofAdd a : Multiplicative S), by rw [hcoe, ha₀]⟩,
        ⟨(Multiplicative.ofAdd a₀ : Multiplicative S), by rw [hcoe]⟩⟩⟩, he_idem⟩
  · obtain ⟨G, ⟨_, _, _, hid, _, hinv⟩, hxG⟩ := hMem (Multiplicative.toAdd x)
    obtain ⟨y, _, hxy, _⟩ := hinv x hxG
    exact ⟨y, by rw [isInnerInverse_iff, hxy, (hid x hxG).1]⟩
end ArchimedeanAndClifford

end AddCommSemigroup

/-! ### 5. Nontrivial Witnesses -/

namespace AddCommSemigroup

section Witnesses
private def finMonogenicEquiv (m r : ℕ+) :
    Semigroup.FinMonogenic m r ≃* Multiplicative (Additive (Semigroup.FinMonogenic m r)) where
  toFun a := Multiplicative.ofAdd (Additive.ofMul a)
  invFun a := Additive.toMul (Multiplicative.toAdd a)
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl

/-- Witness on `Additive (Semigroup.FinMonogenic 2 2)`: index, period, idempotent exponent,
Archimedean property, failure of regularity, and idempotent-sum-freeness separation. -/
theorem finMonogenic_two_two_witness :
    let S := Additive (Semigroup.FinMonogenic 2 2)
    let hP : Semigroup.IsPeriodic (Multiplicative S) := Semigroup.IsPeriodic.of_finite _
    let x : S := Additive.ofMul (Semigroup.FinMonogenic.gen (m := 2) (r := 2))
    Nontrivial S ∧ AddSemigroup.monogenicIndex hP x = 2 ∧
      AddSemigroup.monogenicPeriod hP x = 2 ∧ AddSemigroup.idempExp hP x = 2 ∧
      IsArchimedean S ∧ ¬ Semigroup.IsRegular (Multiplicative S) ∧
      IsIdempotentSumFree (fun _ : Fin 1 ↦ x) ∧ ¬ IsIdempotentSumFree (fun _ : Fin 2 ↦ x) := by
  intro S hP x
  have hFin : Finite S := Finite.of_equiv (Semigroup.FinMonogenic 2 2) Additive.ofMul
  have hNonempty : Nonempty S := ⟨x⟩
  have hNontriv : Nontrivial S :=
    ⟨⟨x, x + x, fun h ↦ absurd (congrArg Additive.toMul h) (by decide)⟩⟩
  have hHasIP : Semigroup.HasIndexPeriod (Multiplicative.ofAdd x) 2 2 := by
    have hgen := Semigroup.hasIndexPeriod_gen (m := 2) (r := 2)
    have hmap : ∀ n : ℕ+, Semigroup.ppow (Multiplicative.ofAdd x) n =
        finMonogenicEquiv 2 2 (Semigroup.ppow Semigroup.FinMonogenic.gen n) := fun n ↦
      (Semigroup.map_ppow (finMonogenicEquiv 2 2).toMulHom Semigroup.FinMonogenic.gen n).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [hmap 2, hmap (2 + 2)]; exact congrArg (finMonogenicEquiv 2 2) hgen.1
    · intro m' r' hm'; refine hgen.2.1 m' r' ((finMonogenicEquiv 2 2).injective ?_)
      rw [← hmap m', ← hmap (m' + r')]; exact hm'
    · intro r' hr'; refine hgen.2.2 r' ((finMonogenicEquiv 2 2).injective ?_)
      rw [← hmap 2, ← hmap (2 + r')]; exact hr'
  obtain ⟨hk, hn⟩ := AddSemigroup.monogenicIndex_period_eq_of_hasIndexPeriod hP hHasIP
  have hidExp : AddSemigroup.idempExp hP x = 2 := by
    apply PNat.eq; rw [AddSemigroup.idempExp_def, hk, hn]; decide
  have hArchi : IsArchimedean S := by
    refine (isArchimedean_iff_existsUnique_isIdempotentElem S).mpr ?_
    refine ⟨AddSemigroup.idemp hP x, AddSemigroup.isIdempotentElem_idemp hP x, fun e he ↦ ?_⟩
    have h2 : AddSemigroup.idemp hP x = x + x := by rw [AddSemigroup.idemp_def, hidExp]; rfl
    have hid_val : (Additive.toMul (AddSemigroup.idemp hP x)).val.val = 1 := by rw [h2]; decide
    rcases e with ⟨⟨i, hi⟩⟩
    have hi3 : i < 3 := by simpa using hi
    have he_mul := congrArg (fun z : Semigroup.FinMonogenic 2 2 ↦ z.val.val) he
    change ((⟨⟨i, hi⟩⟩ : Semigroup.FinMonogenic 2 2) * ⟨⟨i, hi⟩⟩).val.val = i at he_mul
    rw [Semigroup.FinMonogenic.val_mul] at he_mul; dsimp only at he_mul
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact absurd he_mul (by decide)
    · exact congrArg Additive.ofMul (Semigroup.FinMonogenic.ext (Fin.ext hid_val.symm))
    · exact absurd he_mul (by decide)
  have hNotReg : ¬ Semigroup.IsRegular (Multiplicative S) := fun hReg ↦ by
    have hmem := (isRegular_iff_forall_memSubgroup S).mp hReg x
    have h1 := (AddSemigroup.hasIndexPeriod_monogenicIndex_period hP x
      ).memSubgroup_iff_index_eq_one.mp hmem
    rw [hk] at h1; exact absurd h1 (by decide)
  have hFree1 : IsIdempotentSumFree (fun _ : Fin 1 ↦ x) :=
    isIdempotentSumFree_one_iff.mpr fun h ↦ absurd (congrArg (fun z ↦ z.val.val) h) (by decide)
  have hNotFree2 : ¬ IsIdempotentSumFree (fun _ : Fin 2 ↦ x) := fun h ↦ by
    have h2 : IsIdempotentElem (Multiplicative.ofAdd (finsetSum Finset.univ
        Finset.univ_nonempty (fun _ : Fin 2 ↦ x))) := by
      have hsum : finsetSum Finset.univ Finset.univ_nonempty (fun _ : Fin 2 ↦ x) = x + x := by
        rw [finsetSum_const Finset.univ Finset.univ_nonempty x]; rfl
      rw [hsum]; change x + x + (x + x) = x + x
      exact congrArg Additive.ofMul (by decide : (Semigroup.FinMonogenic.gen (m := 2) (r := 2) *
        Semigroup.FinMonogenic.gen) * (Semigroup.FinMonogenic.gen * Semigroup.FinMonogenic.gen) =
        Semigroup.FinMonogenic.gen * Semigroup.FinMonogenic.gen)
    exact h Finset.univ Finset.univ_nonempty h2
  exact ⟨hNontriv, hk, hn, hidExp, hArchi, hNotReg, hFree1, hNotFree2⟩

/-- Concrete witness on `ZMod 2`: Davenport constant, Erdős–Burgess constant, and reducible vs
irreducible sequence separation. -/
theorem zmod_two_davenport_witness :
    Nontrivial (ZMod 2) ∧ davenportConstant (ZMod 2) = 2 ∧
      erdosBurgessConstant (ZMod 2) = 2 ∧ ¬ IsAddReducible (fun _ : Fin 1 ↦ (1 : ZMod 2)) ∧
      IsAddReducible (fun _ : Fin 2 ↦ (1 : ZMod 2)) := by
  have hd2 : davenportConstant (ZMod 2) = 2 := by
    rw [davenportConstant_eq_addCommGroup, AddCommGroup.davenportConstant_zmod]; rfl
  refine ⟨inferInstance, hd2, (erdosBurgessConstant_eq_davenportConstant (ZMod 2)).trans hd2,
    fun h ↦ ?_, isAddReducible_of_davenportConstant_le (hd2 ▸ le_rfl) _⟩
  exact (isAddReducible_of_addCommGroup_iff.mp h).2
    (AddCommMonoid.isZeroSumFree_one_iff.mpr (by decide))

/-- Non-tautology witness: `Additive (WithZero Unit)` has two distinct idempotents and is not
Archimedean. -/
theorem not_isArchimedean_additive_withZero_unit :
    Nontrivial (Additive (WithZero Unit)) ∧ ¬ IsArchimedean (Additive (WithZero Unit)) := by
  refine ⟨inferInstance, fun hA ↦ ?_⟩
  have h0 : IsIdempotentElem (Multiplicative.ofAdd (0 : Additive (WithZero Unit))) :=
    IsIdempotentElem.one
  have hz : IsIdempotentElem (Multiplicative.ofAdd (Additive.ofMul (0 : WithZero Unit))) :=
    show (0 : WithZero Unit) * 0 = 0 from zero_mul 0
  exact WithZero.coe_ne_zero (congrArg Additive.toMul (hA.subsingleton_idempotent h0 hz))
end Witnesses

end AddCommSemigroup
