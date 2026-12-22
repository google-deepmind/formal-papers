module

public import PaperLib.LinearAlgebra.CliffordAlgebra.CharFreeBasis
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic

import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Conjugation

/-!
# Symplectic Polar Frames, Étale Star Folding, and Casimir–Arf Quadratic Centers

On an orthogonal sum of `m` binary planes over an arbitrary commutative ring `R` equipped with a
*symplectic polar frame* `(e, f)` (`QuadraticMap.polar Q (e i) (f j) = δ_{i j}`), folding the plane
Casimir elements `z_i = ι_Q(e_i) ι_Q(f_i) ∈ even Q` under `etaleStar x y = x + y - 2 * (x * y)`
produces `casimirArf Q e f ∈ Z(Cl_0(M, Q))` satisfying `z * ι_Q(v) = ι_Q(v) * (1 - z)` and
`z ^ 2 - z + Δ · 1 = 0`, identifying `R[X]/(X^2 - X + Δ) ≃ₐ[R] Algebra.adjoin R {z}` for `0 < m`.

## Main declarations

* `CliffordAlgebra.planeCasimir`, `CliffordAlgebra.casimirArf`, `CliffordAlgebra.arfScalar`:
  plane Casimir elements, Casimir–Arf fold, and Arf scalar (`planeCasimir_sq_sub_self`,
  `planeCasimir_mul_ι_left`, `planeCasimir_mul_ι_right`).
* `CliffordAlgebra.commute_planeCasimir`, `CliffordAlgebra.casimirArf_sq_sub_self`,
  `CliffordAlgebra.reverseEven_casimirArf_of_even`, `CliffordAlgebra.reverseEven_casimirArf_of_odd`,
  `CliffordAlgebra.casimirArf_mul_ι`, `CliffordAlgebra.casimirArf_mem_center`,
  `CliffordAlgebra.linearIndependent_one_casimirArf`,
  `CliffordAlgebra.adjoinRootEquivAdjoinCasimirArf`, `CliffordAlgebra.dickson_scalar_relations`,
  `CliffordAlgebra.dicksonHomOfCenter`: main Casimir–Arf and domain Dickson theorems.
-/

public section

open Polynomial

namespace CliffordAlgebra


/-! ### 1. Single-plane Casimir identities -/

section PlaneCasimir

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (Q : QuadraticForm R M) {m : ℕ}

/-- The `i`-th binary plane Casimir element `z_i = ι_Q(e_i) ι_Q(f_i) ∈ even Q`. -/
@[expose] def planeCasimir (e f : Fin m → M) (i : Fin m) : even Q :=
  (even.ι Q).bilin (e i) (f i)

/-- Defining formula for `planeCasimir`. -/
theorem planeCasimir_def (e f : Fin m → M) (i : Fin m) :
    planeCasimir Q e f i = (even.ι Q).bilin (e i) (f i) := rfl

/-- Coercion of `planeCasimir Q e f i` to `CliffordAlgebra Q` is `ι Q (e i) * ι Q (f i)`. -/
@[simp, grind =] theorem coe_planeCasimir (e f : Fin m → M) (i : Fin m) :
    (planeCasimir Q e f i : CliffordAlgebra Q) = ι Q (e i) * ι Q (f i) :=
  coe_even_ι_bilin Q (e i) (f i)

/-- The Casimir–Arf element `z_Q(e, f) ∈ even Q`, defined by folding `planeCasimir Q e f` under
`etaleStar` with empty fold `0`. -/
@[expose] def casimirArf (e f : Fin m → M) : even Q :=
  List.foldr etaleStar 0 (List.ofFn (planeCasimir Q e f))

/-- Defining formula for `casimirArf`. -/
theorem casimirArf_def (e f : Fin m → M) :
    casimirArf Q e f = List.foldr etaleStar 0 (List.ofFn (planeCasimir Q e f)) := rfl

/-- Empty-frame evaluation `casimirArf Q e f = 0` for `m = 0`. -/
@[simp] theorem casimirArf_zero (e f : Fin 0 → M) : casimirArf Q e f = 0 := rfl

/-- Single-plane evaluation `casimirArf Q e f = planeCasimir Q e f 0` for `m = 1`. -/
@[simp] theorem casimirArf_one (e f : Fin 1 → M) : casimirArf Q e f = planeCasimir Q e f 0 := by
  simp [casimirArf, List.ofFn_succ]

/-- The Arf scalar `Δ_Q(e, f) ∈ R`, defined by folding the plane norm products `Q (e i) * Q (f i)`
under `arfDiscrOp` with empty fold `0`. -/
@[expose] def arfScalar (e f : Fin m → M) : R :=
  List.foldr arfDiscrOp 0 (List.ofFn fun i ↦ Q (e i) * Q (f i))

/-- Defining formula for `arfScalar`. -/
theorem arfScalar_def (e f : Fin m → M) :
    arfScalar Q e f = List.foldr arfDiscrOp 0 (List.ofFn fun i ↦ Q (e i) * Q (f i)) := rfl

/-- Empty-frame evaluation `arfScalar Q e f = 0` for `m = 0`. -/
@[simp] theorem arfScalar_zero (e f : Fin 0 → M) : arfScalar Q e f = 0 := rfl

/-- Single-plane evaluation `arfScalar Q e f = Q (e 0) * Q (f 0)` for `m = 1`. -/
@[simp] theorem arfScalar_one (e f : Fin 1 → M) : arfScalar Q e f = Q (e 0) * Q (f 0) := by
  simp [arfScalar, List.ofFn_succ]

variable {Q}

/-- For a symplectic pair `B_Q(e_i, f_i) = 1`, `z_i + ι_Q(f_i) ι_Q(e_i) = 1`. -/
theorem planeCasimir_add_swap {e f : Fin m → M} {i : Fin m}
    (h : QuadraticMap.polar Q (e i) (f i) = 1) :
    planeCasimir Q e f i + (even.ι Q).bilin (f i) (e i) = 1 := by
  rw [planeCasimir, even_ι_bilin_add_swap, h, map_one]

/-- Under Clifford reversal on `even Q`, `reverseEven Q z_i = 1 - z_i` when `B_Q(e_i, f_i) = 1`. -/
@[simp, grind =] theorem reverseEven_planeCasimir {e f : Fin m → M} {i : Fin m}
    (h : QuadraticMap.polar Q (e i) (f i) = 1) :
    reverseEven Q (planeCasimir Q e f i) = 1 - planeCasimir Q e f i := by
  rw [planeCasimir, reverseEven_ι]; exact eq_sub_of_add_eq' (planeCasimir_add_swap h)

/-- Single-plane quadratic relation `z_i ^ 2 - z_i + Q(e_i) Q(f_i) · 1 = 0`. -/
theorem planeCasimir_sq_sub_self {e f : Fin m → M} {i : Fin m}
    (h : QuadraticMap.polar Q (e i) (f i) = 1) :
    planeCasimir Q e f i ^ 2 - planeCasimir Q e f i +
      algebraMap R (even Q) (Q (e i) * Q (f i)) = 0 := by
  apply Subtype.ext
  have hfe : ι Q (f i) * ι Q (e i) = 1 - ι Q (e i) * ι Q (f i) :=
    eq_sub_of_add_eq' (by simpa using congrArg Subtype.val (planeCasimir_add_swap h))
  have hsq : (ι Q (e i) * ι Q (f i)) * (ι Q (e i) * ι Q (f i)) =
      ι Q (e i) * ι Q (f i) - algebraMap R (CliffordAlgebra Q) (Q (e i) * Q (f i)) := by
    calc (ι Q (e i) * ι Q (f i)) * (ι Q (e i) * ι Q (f i))
        = ι Q (e i) * (ι Q (f i) * ι Q (e i)) * ι Q (f i) := by noncomm_ring
      _ = ι Q (e i) * (1 - ι Q (e i) * ι Q (f i)) * ι Q (f i) := by rw [hfe]
      _ = ι Q (e i) * ι Q (f i) - (ι Q (e i) * ι Q (e i)) * (ι Q (f i) * ι Q (f i)) := by
          noncomm_ring
      _ = ι Q (e i) * ι Q (f i) - algebraMap R (CliffordAlgebra Q) (Q (e i) * Q (f i)) := by
          rw [ι_sq_scalar, ι_sq_scalar, ← map_mul (algebraMap R (CliffordAlgebra Q))]
  simp only [Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_algebraMap,
    ZeroMemClass.coe_zero, sq, Subalgebra.coe_mul, coe_planeCasimir, hsq]
  abel

/-- Left generator intertwining `z_i * ι_Q(e_i) = ι_Q(e_i) * (1 - z_i)`. -/
theorem planeCasimir_mul_ι_left {e f : Fin m → M} {i : Fin m}
    (h : QuadraticMap.polar Q (e i) (f i) = 1) :
    (planeCasimir Q e f i : CliffordAlgebra Q) * ι Q (e i) =
      ι Q (e i) * (1 - (planeCasimir Q e f i : CliffordAlgebra Q)) := by
  have hfe : ι Q (f i) * ι Q (e i) = 1 - ι Q (e i) * ι Q (f i) :=
    eq_sub_of_add_eq' (by simpa using congrArg Subtype.val (planeCasimir_add_swap h))
  rw [coe_planeCasimir, mul_assoc, hfe]

/-- Right generator intertwining `z_i * ι_Q(f_i) = ι_Q(f_i) * (1 - z_i)`. -/
theorem planeCasimir_mul_ι_right {e f : Fin m → M} {i : Fin m}
    (h : QuadraticMap.polar Q (e i) (f i) = 1) :
    (planeCasimir Q e f i : CliffordAlgebra Q) * ι Q (f i) =
      ι Q (f i) * (1 - (planeCasimir Q e f i : CliffordAlgebra Q)) := by
  have hfe : 1 - ι Q (e i) * ι Q (f i) = ι Q (f i) * ι Q (e i) :=
    (eq_sub_of_add_eq' (by simpa using congrArg Subtype.val (planeCasimir_add_swap h))).symm
  rw [coe_planeCasimir, hfe, ← mul_assoc, ι_sq_scalar, Algebra.commutes, ← ι_sq_scalar, mul_assoc]

/-- `planeCasimir Q e f i` commutes with `ι Q w` for every vector `w` polar-orthogonal to `e i`
and `f i`. -/
theorem planeCasimir_commute_ι_of_polar_eq_zero {e f : Fin m → M} {i : Fin m} {w : M}
    (he : QuadraticMap.polar Q (e i) w = 0) (hf : QuadraticMap.polar Q (f i) w = 0) :
    Commute (planeCasimir Q e f i : CliffordAlgebra Q) (ι Q w) := by
  have c1 : ι Q (e i) * ι Q w = -(ι Q w * ι Q (e i)) :=
    eq_neg_of_add_eq_zero_left (by simpa [he] using ι_mul_ι_add_swap (Q := Q) (e i) w)
  have c2 : ι Q (f i) * ι Q w = -(ι Q w * ι Q (f i)) :=
    eq_neg_of_add_eq_zero_left (by simpa [hf] using ι_mul_ι_add_swap (Q := Q) (f i) w)
  rw [commute_iff_eq, coe_planeCasimir, mul_assoc, c2, mul_neg, ← mul_assoc, c1, neg_mul, neg_neg,
    mul_assoc]

/-- In any symplectic polar frame, the plane Casimir elements `z_0, ..., z_{m-1}` pairwise
commute. -/
theorem commute_planeCasimir {e f : Fin m → M} (hf_symp : Q.IsSymplecticPolarFrame e f)
    (i j : Fin m) : Commute (planeCasimir Q e f i) (planeCasimir Q e f j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · rw [commute_iff_eq]; apply Subtype.ext
    simp only [Subalgebra.coe_mul, coe_planeCasimir Q e f j]
    exact ((planeCasimir_commute_ι_of_polar_eq_zero (hf_symp.2.1 i j hij)
      (by rw [QuadraticMap.polar_comm]; simpa [Ne.symm hij] using hf_symp.1 j i)).mul_right
      (planeCasimir_commute_ι_of_polar_eq_zero (by simpa [hij] using hf_symp.1 i j)
        (hf_symp.2.2 i j hij))).eq

end PlaneCasimir

/-! ### 2. Centrality, ordered symplectic basis, and `AdjoinRoot` presentation -/

section SymplecticPresentation

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (Q : QuadraticForm R M) {m : ℕ}
private lemma commute_foldr_etaleStar {A : Type*} [Ring A] {u : A} :
    ∀ {l : List A}, (∀ x ∈ l, Commute u x) → Commute u (List.foldr etaleStar 0 l)
  | [], _ => Commute.zero_right u
  | a :: l, h => by
    have ha := h a List.mem_cons_self
    have hl := commute_foldr_etaleStar fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    simpa only [List.foldr_cons, etaleStar_def] using
      (ha.add_right hl).sub_right ((Commute.ofNat_right u 2).mul_right (ha.mul_right hl))

private lemma foldr_etaleStar_sq_sub_self {A : Type*} [Ring A] [Algebra R A] :
    ∀ {n : ℕ} (z : Fin n → A) (c : Fin n → R),
      (∀ i j, Commute (z i) (z j)) →
      (∀ i, z i ^ 2 - z i + algebraMap R A (c i) = 0) →
      (List.foldr etaleStar 0 (List.ofFn z)) ^ 2 -
        List.foldr etaleStar 0 (List.ofFn z) +
        algebraMap R A (List.foldr arfDiscrOp 0 (List.ofFn c)) = 0
  | 0, _, _, _, _ => by simp
  | _ + 1, z, c, hcomm, hsq => by
    simp only [List.ofFn_succ, List.foldr_cons]
    refine etaleStar_sq_sub_self ?_ (hsq 0)
      (foldr_etaleStar_sq_sub_self (fun i ↦ z i.succ) (fun i ↦ c i.succ)
        (fun i j ↦ hcomm i.succ j.succ) (fun i ↦ hsq i.succ))
    exact commute_foldr_etaleStar fun x hx ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hcomm 0 _

variable {Q}

/-- In any symplectic polar frame `(e, f)` of half-rank `m`, `casimirArf Q e f` satisfies
`z ^ 2 - z + Δ · 1 = 0` with `Δ = arfScalar Q e f`. -/
theorem casimirArf_sq_sub_self {e f : Fin m → M} (hf : Q.IsSymplecticPolarFrame e f) :
    casimirArf Q e f ^ 2 - casimirArf Q e f + algebraMap R (even Q) (arfScalar Q e f) = 0 :=
  foldr_etaleStar_sq_sub_self (planeCasimir Q e f) (fun i ↦ Q (e i) * Q (f i))
    (commute_planeCasimir hf) fun i ↦ planeCasimir_sq_sub_self (by simpa using hf.1 i i)

private lemma reverseEven_etaleStar_of_commute {x y : even Q} (hxy : Commute x y) :
    reverseEven Q (etaleStar x y) = etaleStar (reverseEven Q x) (reverseEven Q y) := by
  have hr : reverseEven Q y * reverseEven Q x = reverseEven Q x * reverseEven Q y := by
    rw [← reverseEven_mul, ← reverseEven_mul, hxy.eq]
  have h2 : reverseEven Q (2 * (x * y)) = 2 * reverseEven Q (x * y) := by
    rw [two_mul, map_add, two_mul]
  rw [etaleStar_def, etaleStar_def, map_sub, map_add, h2, reverseEven_mul, hr]

private lemma reverseEven_foldr_etaleStar :
    ∀ {l : List (even Q)}, l.Pairwise Commute → (∀ x ∈ l, reverseEven Q x = 1 - x) →
      reverseEven Q (List.foldr etaleStar 0 l) =
        if Even l.length then List.foldr etaleStar 0 l else 1 - List.foldr etaleStar 0 l
  | [], _, _ => by simp
  | [a], _, hrev => by simp [hrev a List.mem_cons_self]
  | a :: b :: l, hcomm, hrev => by
    obtain ⟨ha_all, hbl⟩ := List.pairwise_cons.mp hcomm
    obtain ⟨hb_all, hl⟩ := List.pairwise_cons.mp hbl
    have ih := reverseEven_foldr_etaleStar hl
      fun x hx ↦ hrev x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx))
    rw [List.foldr_cons, reverseEven_etaleStar_of_commute (commute_foldr_etaleStar ha_all),
      List.foldr_cons, reverseEven_etaleStar_of_commute (commute_foldr_etaleStar hb_all),
      hrev a List.mem_cons_self, hrev b (List.mem_cons_of_mem a List.mem_cons_self), ih]
    have heven : Even (a :: b :: l).length ↔ Even l.length := by simp [Nat.even_add_one]
    by_cases hlen : Even l.length
    · rw [ite_eq_left hlen, ite_eq_left (heven.mpr hlen), one_sub_etaleStar b,
        one_sub_etaleStar_one_sub]
    · rw [ite_eq_right hlen, ite_eq_right (mt heven.mp hlen), one_sub_etaleStar_one_sub,
        one_sub_etaleStar]

/-- When `m` is even, `reverseEven Q (casimirArf Q e f) = casimirArf Q e f`. -/
theorem reverseEven_casimirArf_of_even {e f : Fin m → M}
    (hf : Q.IsSymplecticPolarFrame e f) (hm : Even m) :
    reverseEven Q (casimirArf Q e f) = casimirArf Q e f := by
  simpa [casimirArf_def, hm] using reverseEven_foldr_etaleStar
    (List.pairwise_ofFn.mpr fun i j _ ↦ commute_planeCasimir hf i j) fun x hx ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact reverseEven_planeCasimir (by simpa using hf.1 i i)

/-- When `m` is odd, `reverseEven Q (casimirArf Q e f) = 1 - casimirArf Q e f`. -/
theorem reverseEven_casimirArf_of_odd {e f : Fin m → M}
    (hf : Q.IsSymplecticPolarFrame e f) (hm : Odd m) :
    reverseEven Q (casimirArf Q e f) = 1 - casimirArf Q e f := by
  simpa [casimirArf_def, Nat.not_even_iff_odd.mpr hm] using reverseEven_foldr_etaleStar
    (List.pairwise_ofFn.mpr fun i j _ ↦ commute_planeCasimir hf i j) fun x hx ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact reverseEven_planeCasimir (by simpa using hf.1 i i)

private lemma foldr_etaleStar_mul_intertwine {α A : Type*} [DecidableEq α] [Ring A]
    (z : α → A) (v : A) (i₀ : α) (hi₀ : z i₀ * v = v * (1 - z i₀))
    (hne : ∀ i, i ≠ i₀ → z i * v = v * z i) :
    ∀ {l : List α}, l.Nodup →
      List.foldr etaleStar 0 (l.map z) * v =
        v * (if i₀ ∈ l then 1 - List.foldr etaleStar 0 (l.map z)
          else List.foldr etaleStar 0 (l.map z))
  | [], _ => by simp
  | a :: l, hnodup => by
    obtain ⟨ha_not, hl_nodup⟩ := List.nodup_cons.mp hnodup
    have ih := foldr_etaleStar_mul_intertwine z v i₀ hi₀ hne hl_nodup
    simp only [List.map_cons, List.foldr_cons, List.mem_cons]
    set w := List.foldr etaleStar 0 (l.map z)
    have step : ∀ u u' w' : A, z a * v = v * u → w * v = v * w' → etaleStar u w' = u' →
        etaleStar (z a) w * v = v * u' := fun u u' w' hzv hwv hu' ↦ by
      calc etaleStar (z a) w * v = z a * v + w * v - 2 * (z a * (w * v)) := by
            simp only [etaleStar_def]; noncomm_ring
        _ = v * u + v * w' - 2 * ((v * u) * w') := by
            rw [hwv, ← mul_assoc (z a) v w', hzv]
        _ = v * etaleStar u w' := by simp only [etaleStar_def]; noncomm_ring
        _ = v * u' := by rw [hu']
    by_cases hai₀ : i₀ = a
    · subst hai₀; simp only [true_or, ↓reduceIte]; simp only [ha_not, ↓reduceIte] at ih
      exact step (1 - z i₀) (1 - etaleStar (z i₀) w) w hi₀ ih (one_sub_etaleStar _ _)
    · have ha_comm := hne a (Ne.symm hai₀)
      by_cases hi₀l : i₀ ∈ l <;> simp only [hai₀, hi₀l, or_true, or_self, ↓reduceIte] at ih ⊢
      · exact step (z a) (1 - etaleStar (z a) w) (1 - w) ha_comm ih (etaleStar_one_sub _ _)
      · exact step (z a) (etaleStar (z a) w) w ha_comm ih rfl

/-- Global generator intertwining `z * ι_Q(v) = ι_Q(v) * (1 - z)` for any spanning symplectic
polar frame `(e, f)`. -/
theorem casimirArf_mul_ι_of_span {e f : Fin m → M}
    (hf : Q.IsSymplecticPolarFrame e f)
    (hspan : Submodule.span R (Set.range e ∪ Set.range f) = ⊤) (v : M) :
    (casimirArf Q e f : CliffordAlgebra Q) * ι Q v =
      ι Q v * (1 - (casimirArf Q e f : CliffordAlgebra Q)) := by
  have hcoe_fold : ∀ l : List (even Q),
      ((List.foldr etaleStar 0 l : even Q) : CliffordAlgebra Q) =
        List.foldr etaleStar 0 (l.map Subtype.val) := fun l ↦ by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldr_cons, List.map_cons, etaleStar_def, Subalgebra.coe_sub,
        Subalgebra.coe_add, Subalgebra.coe_mul, ih]
      rfl
  have hcas : (casimirArf Q e f : CliffordAlgebra Q) =
      List.foldr etaleStar 0
        ((List.finRange m).map fun i ↦ (planeCasimir Q e f i : CliffordAlgebra Q)) := by
    rw [casimirArf_def, hcoe_fold, List.ofFn_eq_map, List.map_map]; rfl
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add, mul_add, add_mul, hx, hy])
    (fun r x _ hx ↦ by rw [map_smul, mul_smul_comm, smul_mul_assoc, hx])
    (hspan ▸ Submodule.mem_top : v ∈ Submodule.span R (Set.range e ∪ Set.range f))
  rintro w (⟨i₀, rfl⟩ | ⟨i₀, rfl⟩) <;> rw [hcas]
  · simpa [List.mem_finRange i₀] using foldr_etaleStar_mul_intertwine
      (fun i ↦ (planeCasimir Q e f i : CliffordAlgebra Q)) (ι Q (e i₀)) i₀
      (planeCasimir_mul_ι_left (by simpa using hf.1 i₀ i₀))
      (fun i hi ↦ (planeCasimir_commute_ι_of_polar_eq_zero (hf.2.1 i i₀ hi)
        (by rw [QuadraticMap.polar_comm]; simpa [Ne.symm hi] using hf.1 i₀ i)).eq)
      (List.nodup_finRange m)
  · simpa [List.mem_finRange i₀] using foldr_etaleStar_mul_intertwine
      (fun i ↦ (planeCasimir Q e f i : CliffordAlgebra Q)) (ι Q (f i₀)) i₀
      (planeCasimir_mul_ι_right (by simpa using hf.1 i₀ i₀))
      (fun i hi ↦ (planeCasimir_commute_ι_of_polar_eq_zero (by simpa [hi] using hf.1 i i₀)
        (hf.2.2 i i₀ hi)).eq)
      (List.nodup_finRange m)

/-- Span of `(b ∘ inl)` and `(b ∘ inr)` equals `⊤` for any basis `b : Basis (Fin m ⊕ Fin m) R M`. -/
theorem span_symplectic_basis (b : Module.Basis (Fin m ⊕ Fin m) R M) :
    Submodule.span R (Set.range (fun i ↦ b (.inl i)) ∪ Set.range (fun i ↦ b (.inr i))) = ⊤ := by
  have h : Set.range (fun i ↦ b (.inl i)) ∪ Set.range (fun i ↦ b (.inr i)) = Set.range b := by
    ext; simp [Sum.exists]
  rw [h, b.span_eq]

/-- Global generator intertwining `z * ι_Q(v) = ι_Q(v) * (1 - z)` for a symplectic polar basis
`b`. -/
theorem casimirArf_mul_ι (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) (v : M) :
    (casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) : CliffordAlgebra Q) * ι Q v =
      ι Q v * (1 - (casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) :
        CliffordAlgebra Q)) :=
  casimirArf_mul_ι_of_span hb (span_symplectic_basis b) v

/-- Centrality `casimirArf Q e f ∈ Subalgebra.center R (even Q)` for any spanning symplectic polar
frame. -/
theorem casimirArf_mem_center_of_span {e f : Fin m → M}
    (hf : Q.IsSymplecticPolarFrame e f)
    (hspan : Submodule.span R (Set.range e ∪ Set.range f) = ⊤) :
    casimirArf Q e f ∈ Subalgebra.center R (even Q) := by
  set z := casimirArf Q e f
  have hz_vec := casimirArf_mul_ι_of_span hf hspan
  have hz_1vec : ∀ v : M,
      (1 - (z : CliffordAlgebra Q)) * ι Q v = ι Q v * (z : CliffordAlgebra Q) :=
    fun v ↦ by rw [sub_mul, one_mul, hz_vec v, mul_sub, mul_one, sub_sub_cancel]
  have hcomm_even : ∀ (y : CliffordAlgebra Q), y ∈ evenOdd Q 0 →
      y * (z : CliffordAlgebra Q) = (z : CliffordAlgebra Q) * y := fun y hy ↦ by
    induction y, hy using even_induction with
    | algebraMap r => exact Algebra.commutes r _
    | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
    | ι_mul_ι_mul m₁ m₂ x _ ih =>
      calc ι Q m₁ * ι Q m₂ * x * (z : CliffordAlgebra Q)
          = ι Q m₁ * (ι Q m₂ * (z : CliffordAlgebra Q)) * x := by rw [mul_assoc, ih]; noncomm_ring
        _ = (ι Q m₁ * (1 - (z : CliffordAlgebra Q))) * ι Q m₂ * x := by
            rw [← hz_1vec m₂]; simp only [mul_assoc]
        _ = (z : CliffordAlgebra Q) * (ι Q m₁ * ι Q m₂ * x) := by
            rw [← hz_vec m₁]; dsimp only [z]; simp only [mul_assoc]
  rw [Subalgebra.mem_center_iff]; rintro ⟨y, hy⟩; apply Subtype.ext
  rw [← Subalgebra.mem_toSubmodule, even_toSubmodule] at hy
  exact hcomm_even y hy

/-- Centrality `casimirArf Q e f ∈ Subalgebra.center R (even Q)` for a symplectic basis `b`. -/
theorem casimirArf_mem_center (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) ∈ Subalgebra.center R (even Q) :=
  casimirArf_mem_center_of_span hb (span_symplectic_basis b)

/-- Ordered product `∏_{i ∈ I} planeCasimir Q e f i ∈ even Q` for `I : Finset (Fin m)`. -/
@[expose] noncomputable def planeCasimirMonomial (Q : QuadraticForm R M) (e f : Fin m → M)
    (I : Finset (Fin m)) : even Q :=
  ((List.finRange m).map fun i ↦ if i ∈ I then planeCasimir Q e f i else 1).prod

/-- Defining formula for `planeCasimirMonomial`. -/
theorem planeCasimirMonomial_def (Q : QuadraticForm R M) (e f : Fin m → M)
    (I : Finset (Fin m)) :
    planeCasimirMonomial Q e f I =
      ((List.finRange m).map fun i ↦ if i ∈ I then planeCasimir Q e f i else 1).prod := rfl

/-- The empty-subset plane Casimir monomial equals `1`. -/
@[simp] theorem planeCasimirMonomial_empty (Q : QuadraticForm R M) (e f : Fin m → M) :
    planeCasimirMonomial Q e f ∅ = 1 := by simp [planeCasimirMonomial_def]

/-- Coercion of `planeCasimirMonomial` into `CliffordAlgebra Q` agrees with the paired subset basis
element `symplecticOrderedBasis b hb (symplecticPairFinset I)`. -/
theorem coe_planeCasimirMonomial_eq_symplecticOrderedBasis
    (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)))
    (I : Finset (Fin m)) :
    (planeCasimirMonomial Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) I : CliffordAlgebra Q) =
      symplecticOrderedBasis b hb (symplecticPairFinset I) := by
  rw [symplecticOrderedBasis_eq_prod_planeFactor b hb, planeCasimirMonomial]
  change (even Q).val _ = _; rw [map_list_prod, List.map_map]
  congr 1; refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply, Subalgebra.coe_val, symplecticPlaneFactor_def]
  have hf : toLex (i, false) ∈ symplecticPairFinset I ↔ i ∈ I := mem_symplecticPairFinset
  have ht : toLex (i, true) ∈ symplecticPairFinset I ↔ i ∈ I := mem_symplecticPairFinset
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi, ite_eq_left (hf.mpr hi), ite_eq_left (ht.mpr hi), coe_planeCasimir]
  · rw [ite_eq_right hi, ite_eq_right (mt hf.mp hi), ite_eq_right (mt ht.mp hi),
      Subalgebra.coe_one, mul_one]

private lemma foldr_etaleStar_mem_span_nonempty {α A : Type*} [DecidableEq α] [Ring A]
    [Algebra R A] (z : α → A) :
    ∀ {l : List α}, l.Nodup →
      List.foldr etaleStar 0 (l.map z) ∈
        Submodule.span R {x : A | ∃ I : Finset α, I.Nonempty ∧ (∀ j ∈ I, j ∈ l) ∧
          x = (l.map fun i ↦ if i ∈ I then z i else 1).prod}
  | [], _ => by simp
  | k :: t, hnod => by
    obtain ⟨hkt, ht_nod⟩ := List.nodup_cons.mp hnod
    let S_t : Set A := {x | ∃ I : Finset α, I.Nonempty ∧ (∀ j ∈ I, j ∈ t) ∧
      x = (t.map fun i ↦ if i ∈ I then z i else 1).prod}
    let S_kt : Set A := {x | ∃ I : Finset α, I.Nonempty ∧ (∀ j ∈ I, j ∈ k :: t) ∧
      x = ((k :: t).map fun i ↦ if i ∈ I then z i else 1).prod}
    have hsub : S_t ⊆ S_kt := by
      rintro _ ⟨I, hne, hj, rfl⟩
      have hkI : k ∉ I := fun h ↦ hkt (hj k h)
      refine ⟨I, hne, fun j hjI ↦ List.mem_cons_of_mem k (hj j hjI), ?_⟩
      simp [hkI]
    have iht := foldr_etaleStar_mem_span_nonempty z ht_nod
    have hzk : z k ∈ Submodule.span R S_kt := Submodule.subset_span
      ⟨{k}, Finset.singleton_nonempty k,
        fun j hj ↦ Finset.mem_singleton.mp hj ▸ List.mem_cons_self, by
          simp only [List.map_cons, Finset.mem_singleton, ↓reduceIte, List.prod_cons]
          rw [List.prod_eq_one fun y hy ↦ by
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
            exact ite_eq_right fun h : i = k ↦ hkt (h ▸ hi), mul_one]⟩
    have hmul : z k * List.foldr etaleStar 0 (t.map z) ∈ Submodule.span R S_kt := by
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [mul_add]; exact Submodule.add_mem _ hx hy)
        (fun r x _ hx ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx) iht
      rintro _ ⟨I, _, hj, rfl⟩
      refine Submodule.subset_span ⟨insert k I, Finset.insert_nonempty k I,
        fun j hjI ↦ (Finset.mem_insert.mp hjI).elim (fun h ↦ h ▸ List.mem_cons_self)
          (fun h ↦ List.mem_cons_of_mem k (hj j h)), ?_⟩
      simp only [List.map_cons, Finset.mem_insert_self, ↓reduceIte, List.prod_cons]
      congr 2; refine List.map_congr_left fun i hi ↦ ?_
      simp [show i ≠ k from fun h ↦ hkt (h ▸ hi)]
    simp only [List.map_cons, List.foldr_cons, etaleStar_def]
    refine Submodule.sub_mem _ (Submodule.add_mem _ hzk (Submodule.span_mono hsub iht)) ?_
    rw [two_mul]; exact Submodule.add_mem _ hmul hmul

/-- For a symplectic polar basis `b` of positive half-rank `0 < m`, `1` and `casimirArf` are
`R`-linearly independent in `even Q` over every commutative ring `R`. -/
theorem linearIndependent_one_casimirArf (hm : 0 < m)
    (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    LinearIndependent R
      ![(1 : even Q), casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let B_basis := symplecticOrderedBasis b hb
  let e := fun i ↦ b (.inl i); let f := fun i ↦ b (.inr i)
  let z := planeCasimir Q e f
  let t : List (Fin (k + 1)) := (List.finRange k).map Fin.succ
  have ht_nod : t.Nodup := (List.nodup_finRange k).map (Fin.succ_injective k)
  have h0_not : (0 : Fin (k + 1)) ∉ t := by simp [t]
  set u := List.foldr etaleStar 0 (t.map z)
  have hcas : casimirArf Q e f = etaleStar (z 0) u := by
    dsimp only [u, t, z]
    rw [casimirArf_def, List.ofFn_succ, List.foldr_cons, List.ofFn_eq_map, List.map_map]; rfl
  have htail_mon : ∀ {I : Finset (Fin (k + 1))}, (∀ j ∈ I, j ∈ t) →
      (t.map fun i ↦ if i ∈ I then z i else 1).prod = planeCasimirMonomial Q e f I ∧
        z 0 * (t.map fun i ↦ if i ∈ I then z i else 1).prod =
          planeCasimirMonomial Q e f (insert 0 I) := by
    intro I hIt
    have h0I : (0 : Fin (k + 1)) ∉ I := fun h ↦ h0_not (hIt 0 h)
    refine ⟨?_, ?_⟩
    · simp only [planeCasimirMonomial, List.finRange_succ, List.map_cons, h0I, ↓reduceIte,
        List.prod_cons, one_mul, t, List.map_map]
      rfl
    · simp only [planeCasimirMonomial, List.finRange_succ, List.map_cons, Finset.mem_insert_self,
        ↓reduceIte, List.prod_cons, t, List.map_map]
      congr 2; refine List.map_congr_left fun j _ ↦ ?_
      dsimp [z]; simp [Fin.succ_ne_zero]
  have hu_coord : ∀ (J : Finset (Fin (k + 1))) (w : even Q), (J = ∅ ∨ J = {0}) →
      w ∈ Submodule.span R {x | ∃ I : Finset (Fin (k + 1)), I.Nonempty ∧ (∀ j ∈ I, j ∈ t) ∧
        x = (t.map fun i ↦ if i ∈ I then z i else 1).prod} →
      B_basis.coord (symplecticPairFinset J) (w : CliffordAlgebra Q) = 0 ∧
        B_basis.coord (symplecticPairFinset J) ((z 0 * w : even Q) : CliffordAlgebra Q) = 0 := by
    intro J w hJ hw
    refine Submodule.span_induction ?_ (by simp [Module.Basis.coord_apply])
      (fun x y _ _ hx hy ↦ ⟨by rw [Subalgebra.coe_add, map_add, hx.1, hy.1, add_zero],
        by rw [mul_add, Subalgebra.coe_add, map_add, hx.2, hy.2, add_zero]⟩)
      (fun r x _ hx ↦ ⟨by rw [Subalgebra.coe_smul, map_smul, hx.1, smul_zero],
        by rw [mul_smul_comm, Subalgebra.coe_smul, map_smul, hx.2, smul_zero]⟩) hw
    rintro _ ⟨I, ⟨j₀, hj₀⟩, hIt, rfl⟩
    have hj₀_ne : j₀ ≠ 0 := by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp (hIt j₀ hj₀); exact Fin.succ_ne_zero a
    rw [(htail_mon hIt).2, (htail_mon hIt).1,
      coe_planeCasimirMonomial_eq_symplecticOrderedBasis b hb,
      coe_planeCasimirMonomial_eq_symplecticOrderedBasis b hb]
    have hne1 : symplecticPairFinset I ≠ symplecticPairFinset J := fun h ↦ by
      have hjJ : j₀ ∈ J := symplecticPairFinset_injective h ▸ hj₀
      rcases hJ with rfl | rfl <;> simp [hj₀_ne] at hjJ
    have hne2 : symplecticPairFinset (insert 0 I) ≠ symplecticPairFinset J := fun h ↦ by
      have hjJ : j₀ ∈ J := symplecticPairFinset_injective h ▸ Finset.mem_insert_of_mem hj₀
      rcases hJ with rfl | rfl <;> simp [hj₀_ne] at hjJ
    dsimp only [B_basis]; simp [Module.Basis.coord_apply, hne1, hne2]
  have hu_mem := foldr_etaleStar_mem_span_nonempty (R := R) z ht_nod
  have hz0 : (z 0 : CliffordAlgebra Q) = B_basis (symplecticPairFinset {0}) := by
    have h := (htail_mon (I := ∅) (by simp)).2
    simp only [Finset.notMem_empty, ↓reduceIte, List.map_const', List.prod_replicate, one_pow,
      mul_one, Finset.insert_empty] at h
    rw [h, coe_planeCasimirMonomial_eq_symplecticOrderedBasis b hb]
  have hone : (1 : CliffordAlgebra Q) = B_basis (symplecticPairFinset ∅) := by
    simp [B_basis]
  rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
  have hcoe := congrArg (even Q).val hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul, map_one, map_zero,
    Subalgebra.coe_val] at hcoe
  change g 0 • (1 : CliffordAlgebra Q) + g 1 • (casimirArf Q e f : CliffordAlgebra Q) = 0 at hcoe
  rw [hcas, etaleStar_def, Subalgebra.coe_sub, Subalgebra.coe_add,
    show ((2 * (z 0 * u) : even Q) : CliffordAlgebra Q) = (2 : R) • ↑(z 0 * u) by
      rw [two_mul, Subalgebra.coe_add, two_smul], hz0, hone] at hcoe
  have hc0 := congrArg (B_basis.coord (symplecticPairFinset ∅)) hcoe
  have hc1 := congrArg (B_basis.coord (symplecticPairFinset {0})) hcoe
  have h1_ne : ({0} : Finset (Fin (k + 1))) ≠ ∅ := (Finset.singleton_nonempty 0).ne_empty
  have h0_ne : (∅ : Finset (Fin (k + 1))) ≠ {0} := h1_ne.symm
  simp only [map_add, map_sub, map_smul, map_zero, (hu_coord ∅ u (Or.inl rfl) hu_mem).1,
    (hu_coord ∅ u (Or.inl rfl) hu_mem).2, (hu_coord {0} u (Or.inr rfl) hu_mem).1,
    (hu_coord {0} u (Or.inr rfl) hu_mem).2,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
    symplecticPairFinset_injective.eq_iff, h1_ne, h0_ne, ↓reduceIte,
    add_zero, sub_zero, smul_eq_mul, mul_one, mul_zero, zero_add] at hc0 hc1
  intro i; fin_cases i
  · exact hc0
  · exact hc1

/-- Every element of `Algebra.adjoin R {z}` for an element `z` satisfying `z ^ 2 - z + Δ · 1 = 0`
has the `R`-linear form `a · 1 + b • z`. -/
theorem adjoin_singleton_quadratic_mem {A : Type*} [Ring A] [Algebra R A]
    {z : A} {Δ : R} (hz : z ^ 2 - z + algebraMap R A Δ = 0)
    {w : A} (hw : w ∈ Algebra.adjoin R ({z} : Set A)) :
    ∃ a b : R, w = algebraMap R A a + b • z := by
  have hz2 : z * z = z - algebraMap R A Δ := by
    calc z * z = (z ^ 2 - z + algebraMap R A Δ) + (z - algebraMap R A Δ) := by noncomm_ring
      _ = z - algebraMap R A Δ := by rw [hz, zero_add]
  refine Algebra.adjoin_induction (by rintro _ rfl; exact ⟨0, 1, by simp⟩)
    (fun r ↦ ⟨r, 0, by simp⟩)
    (by rintro x y - - ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        exact ⟨a₁ + a₂, b₁ + b₂, by rw [map_add, add_smul]; abel⟩)
    (by rintro x y - - ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ * a₂ - b₁ * b₂ * Δ, a₁ * b₂ + b₁ * a₂ + b₁ * b₂, ?_⟩
        simp only [Algebra.algebraMap_eq_smul_one] at hz2 ⊢
        calc (a₁ • (1 : A) + b₁ • z) * (a₂ • (1 : A) + b₂ • z)
            = (a₁ * a₂) • (1 : A) + (a₁ * b₂ + b₁ * a₂) • z + (b₁ * b₂) • (z * z) := by
              simp only [add_mul, mul_add, smul_mul_smul_comm, mul_one, one_mul, add_smul]; abel
          _ = (a₁ * a₂ - b₁ * b₂ * Δ) • (1 : A) + (a₁ * b₂ + b₁ * a₂ + b₁ * b₂) • z := by
              rw [hz2, smul_sub, smul_smul]; simp only [sub_smul, add_smul]; abel) hw

private noncomputable def casimirArfLiftAlgHom (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    AdjoinRoot (X ^ 2 - X + C (arfScalar Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)))) →ₐ[R]
      Algebra.adjoin R
        ({casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))} : Set (even Q)) :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _)
    ⟨casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)),
      Algebra.subset_adjoin (Set.mem_singleton _)⟩
    (Subtype.ext <| by
      rw [eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]; exact casimirArf_sq_sub_self hb)

private theorem casimirArfLiftAlgHom_bijective (hm : 0 < m)
    (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    Function.Bijective (casimirArfLiftAlgHom b hb) := by
  let z := casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))
  let Δ := arfScalar Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))
  let S := Algebra.adjoin R ({z} : Set (even Q))
  let zA : S := ⟨z, Algebra.subset_adjoin (Set.mem_singleton z)⟩
  have hind := linearIndependent_one_casimirArf hm b hb
  refine ⟨?_, ?_⟩
  · rcases subsingleton_or_nontrivial R with _ | _
    · have : Subsingleton (AdjoinRoot (X ^ 2 - X + C Δ)) := Module.subsingleton R _
      exact Function.injective_of_subsingleton _
    rw [injective_iff_map_eq_zero]; intro u hu
    induction u using AdjoinRoot.induction_on with
    | ih p =>
      rw [casimirArfLiftAlgHom, AdjoinRoot.liftAlgHom_mk] at hu; rw [AdjoinRoot.mk_eq_zero]
      set g : R[X] := X ^ 2 - X + C Δ
      have hdeg : (-X + C Δ : R[X]).degree < (X ^ 2 : R[X]).degree :=
        lt_of_le_of_lt (le_trans (degree_add_le _ _)
          (max_le (by rw [degree_neg, degree_X]) (le_trans degree_C_le (by decide))))
          (by rw [degree_X_pow]; decide)
      have hg : g.Monic := by
        simpa [g, sub_eq_add_neg, add_assoc] using (monic_X_pow 2).add_of_left hdeg
      rw [← modByMonic_eq_zero_iff_dvd hg]
      have hdeg_mod : (p %ₘ g).degree ≤ 1 := by
        have hlt := degree_modByMonic_lt p hg
        have hg_deg : g.degree = 2 := by
          rw [show g = X ^ 2 + (-X + C Δ) by simp [g, sub_eq_add_neg, add_assoc],
            degree_add_eq_left_of_degree_lt hdeg, degree_X_pow]; rfl
        rw [hg_deg] at hlt; exact Order.le_of_lt_succ hlt
      have hr := eq_X_add_C_of_degree_le_one hdeg_mod
      have hmod := congrArg (eval₂ (Algebra.ofId R S : R →+* S) zA)
        (modByMonic_eq_sub_mul_div p g)
      have hroot : (X ^ 2 - X + C Δ).eval₂ (Algebra.ofId R S : R →+* S) zA = 0 := Subtype.ext <| by
        rw [eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]; exact casimirArf_sq_sub_self hb
      rw [eval₂_sub, eval₂_mul, hroot, zero_mul, sub_zero, hu, hr,
        eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_C] at hmod
      have hval : algebraMap R (even Q) ((p %ₘ g).coeff 0) + ((p %ₘ g).coeff 1) • z = 0 := by
        have h1 := congrArg Subtype.val hmod
        rwa [Subalgebra.coe_add, Subalgebra.coe_mul, AlgHom.coe_toRingHom, Algebra.ofId_apply,
          Algebra.ofId_apply, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap,
          ← Algebra.smul_def, add_comm] at h1
      have hc := Fintype.linearIndependent_iff.mp hind ![(p %ₘ g).coeff 0, (p %ₘ g).coeff 1]
        (by rw [Fin.sum_univ_two]; simpa [Algebra.algebraMap_eq_smul_one] using hval)
      have hc0 : (p %ₘ g).coeff 0 = 0 := hc 0
      have hc1 : (p %ₘ g).coeff 1 = 0 := hc 1
      rw [hr, hc0, hc1, map_zero, zero_mul, add_zero]
  · rintro ⟨w, hw⟩
    obtain ⟨a, c, rfl⟩ := adjoin_singleton_quadratic_mem (casimirArf_sq_sub_self hb) hw
    refine ⟨algebraMap R _ a + c • AdjoinRoot.root _, Subtype.ext ?_⟩
    rw [map_add, AlgHom.commutes, map_smul, casimirArfLiftAlgHom, AdjoinRoot.liftAlgHom_root,
      Subalgebra.coe_add, Subalgebra.coe_algebraMap, Subalgebra.coe_smul]

/-- Canonical `R`-algebra isomorphism `R[X] / (X^2 - X + Δ) ≃ₐ[R] Algebra.adjoin R {casimirArf}`
sending `AdjoinRoot.root` to `casimirArf` for any symplectic polar basis of half-rank `m ≥ 1`. -/
noncomputable def adjoinRootEquivAdjoinCasimirArf (hm : 0 < m)
    (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    AdjoinRoot (X ^ 2 - X + C (arfScalar Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)))) ≃ₐ[R]
      Algebra.adjoin R
        ({casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))} : Set (even Q)) :=
  AlgEquiv.ofBijective (casimirArfLiftAlgHom b hb) (casimirArfLiftAlgHom_bijective hm b hb)

/-- The root generator of `AdjoinRoot` maps to `casimirArf` under
`adjoinRootEquivAdjoinCasimirArf`. -/
@[simp] theorem coe_adjoinRootEquivAdjoinCasimirArf_root (hm : 0 < m)
    (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    (adjoinRootEquivAdjoinCasimirArf hm b hb (AdjoinRoot.root _) : even Q) =
      casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) := by
  change (casimirArfLiftAlgHom b hb (AdjoinRoot.root _) : even Q) = _
  rw [casimirArfLiftAlgHom, AdjoinRoot.liftAlgHom_root]

end SymplecticPresentation

/-! ### 3. Characteristic-2 additive formulas, reflection flip, and Dickson character -/

section CharTwoAndReflection

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (Q : QuadraticForm R M) {m : ℕ}

/-- In characteristic `2`, the étale star composition reduces to addition `x + y`. -/
@[simp]
theorem etaleStar_eq_add_charTwo {A : Type*} [Ring A] [CharP A 2] (x y : A) :
    etaleStar x y = x + y := by
  rw [etaleStar_def, CharTwo.two_eq_zero, zero_mul, sub_zero]

/-- In characteristic `2`, the discriminant operation `arfDiscrOp` reduces to addition `c + d`. -/
@[simp]
theorem arfDiscrOp_eq_add_charTwo [CharP R 2] (c d : R) : arfDiscrOp c d = c + d := by
  have h4 : (4 : R) = 0 := by
    rw [show (4 : R) = 2 * 2 by ring, CharTwo.two_eq_zero, zero_mul]
  rw [arfDiscrOp_def, h4, zero_mul, sub_zero]

/-- In characteristic `2`, `casimirArf Q e f = ∑ i, planeCasimir Q e f i`. -/
theorem casimirArf_eq_sum_charTwo [CharP R 2] (e f : Fin m → M) :
    casimirArf Q e f = ∑ i, planeCasimir Q e f i := by
  have hstar : ∀ x y : even Q, etaleStar x y = x + y := fun x y ↦ by
    rw [etaleStar_def, ← map_ofNat (algebraMap R (even Q)) 2, CharTwo.two_eq_zero, map_zero,
      zero_mul, sub_zero]
  have hfold : ∀ l : List (even Q), List.foldr etaleStar 0 l = l.sum := fun l ↦ by
    induction l with
    | nil => rfl
    | cons a t ih => rw [List.foldr_cons, List.sum_cons, hstar, ih]
  rw [casimirArf_def, hfold, List.sum_ofFn]

/-- In characteristic `2`, `arfScalar Q e f = ∑ i, Q (e i) * Q (f i)`. -/
theorem arfScalar_eq_sum_charTwo [CharP R 2] (e f : Fin m → M) :
    arfScalar Q e f = ∑ i, Q (e i) * Q (f i) := by
  have hfold : ∀ l : List R, List.foldr arfDiscrOp 0 l = l.sum := fun l ↦ by
    induction l with
    | nil => rfl
    | cons a t ih => rw [List.foldr_cons, List.sum_cons, arfDiscrOp_eq_add_charTwo, ih]
  rw [arfScalar_def, hfold, List.sum_ofFn]

/-- In characteristic `2`, `z ^ 2 + z = Δ · 1` in `even Q`. -/
theorem casimirArf_sq_add_self_charTwo [CharP R 2] {e f : Fin m → M}
    (hf : Q.IsSymplecticPolarFrame e f) :
    casimirArf Q e f ^ 2 + casimirArf Q e f = algebraMap R (even Q) (arfScalar Q e f) := by
  have h := casimirArf_sq_sub_self hf
  have hneg : ∀ x : even Q, -x = x := fun x ↦
    neg_eq_iff_add_eq_zero.mpr
      (by rw [← two_mul, ← map_ofNat (algebraMap R (even Q)) 2, CharTwo.two_eq_zero, map_zero,
        zero_mul])
  rw [sub_eq_add_neg, hneg] at h
  rw [← hneg (algebraMap R (even Q) _)]
  exact eq_neg_of_add_eq_zero_left h

/-- Unconditionally over any commutative ring `R`, every orthogonal reflection `τ_u` (`Q(u) ∈ Rˣ`)
flips `casimirArf` to `1 - casimirArf` for any spanning symplectic polar frame. -/
theorem evenEquivOfIsometry_reflection_casimirArf {Q : QuadraticForm R M} {e f : Fin m → M}
    (hf : Q.IsSymplecticPolarFrame e f)
    (hspan : Submodule.span R (Set.range e ∪ Set.range f) = ⊤)
    (u : M) [Invertible (Q u)] :
    evenEquivOfIsometry
      (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q
        (TauCeti.QuadraticMap.reflectionOrthogonal Q u))
      (casimirArf Q e f) = 1 - casimirArf Q e f := by
  apply Subtype.ext
  rw [coe_evenEquivOfIsometry_reflection u, Subalgebra.coe_sub, Subalgebra.coe_one]
  have hinter : ι Q u * (casimirArf Q e f : CliffordAlgebra Q) =
      (1 - (casimirArf Q e f : CliffordAlgebra Q)) * ι Q u := by
    have hmul := casimirArf_mul_ι_of_span hf hspan u
    rw [mul_sub, mul_one] at hmul
    calc ι Q u * (casimirArf Q e f : CliffordAlgebra Q)
        = ι Q u - (ι Q u - ι Q u * (casimirArf Q e f : CliffordAlgebra Q)) := by abel
      _ = ι Q u - (casimirArf Q e f : CliffordAlgebra Q) * ι Q u := by rw [← hmul]
      _ = (1 - (casimirArf Q e f : CliffordAlgebra Q)) * ι Q u := by rw [sub_mul, one_mul]
  rw [hinter, mul_assoc, mul_smul_comm, ι_sq_scalar, Algebra.algebraMap_eq_smul_one, smul_smul,
    invOf_mul_self, one_smul, mul_one]


/-- If an isometry equivalence `φ : Q.IsometryEquiv Q'` between spaces with symplectic polar bases
(`0 < m`) sends `casimirArf Q` to `a · 1 + c • casimirArf Q'`, then `2 * a + c = 1`. -/
theorem isometryEquiv_intertwine_scalar {N : Type*} [AddCommGroup N] [Module R N]
    {Q : QuadraticForm R M} {Q' : QuadraticForm R N} (hm : 0 < m)
    (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)))
    (b' : Module.Basis (Fin m ⊕ Fin m) R N)
    (hb' : Q'.IsSymplecticPolarFrame (fun i ↦ b' (.inl i)) (fun i ↦ b' (.inr i)))
    (φ : Q.IsometryEquiv Q') {a c : R}
    (hφz : evenEquivOfIsometry φ (casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) =
      algebraMap R (even Q') a + c • casimirArf Q' (fun i ↦ b' (.inl i)) (fun i ↦ b' (.inr i))) :
    2 * a + c = 1 := by
  let _ : Module.Free R N := Module.Free.of_basis b'
  let z := casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))
  let z' := casimirArf Q' (fun i ↦ b' (.inl i)) (fun i ↦ b' (.inr i))
  let e'₀ := b' (.inl ⟨0, hm⟩)
  have hw := congrArg (equivOfIsometry φ) (casimirArf_mul_ι b hb (φ.symm e'₀))
  simp only [map_mul, map_sub, map_one, equivOfIsometry_apply, map_apply_ι] at hw
  rw [show φ.toIsometry (φ.symm e'₀) = e'₀ from φ.apply_symm_apply e'₀] at hw
  have hcoez : map φ.toIsometry (z : CliffordAlgebra Q) =
      algebraMap R (CliffordAlgebra Q') a + c • (z' : CliffordAlgebra Q') := by
    simpa [coe_evenEquivOfIsometry_apply, equivOfIsometry_apply] using
      congrArg (Subtype.val : even Q' → CliffordAlgebra Q') hφz
  have hlhs : (algebraMap R (CliffordAlgebra Q') a + c • (z' : CliffordAlgebra Q')) * ι Q' e'₀ =
      (a + c) • ι Q' e'₀ - c • (ι Q' e'₀ * (z' : CliffordAlgebra Q')) := by
    rw [add_mul, Algebra.algebraMap_eq_smul_one, smul_one_mul, smul_mul_assoc,
      casimirArf_mul_ι b' hb' e'₀, mul_sub, mul_one, smul_sub, ← add_sub_assoc, ← add_smul]
  have hrhs :
      ι Q' e'₀ * (1 - (algebraMap R (CliffordAlgebra Q') a + c • (z' : CliffordAlgebra Q'))) =
      (1 - a) • ι Q' e'₀ - c • (ι Q' e'₀ * (z' : CliffordAlgebra Q')) := by
    rw [mul_sub, mul_one, mul_add, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
      mul_smul_comm, sub_add_eq_sub_sub, sub_smul, one_smul]
  rw [hcoez, hlhs, hrhs, sub_left_inj] at hw
  have h0 : ((2 * a + c) - 1) • e'₀ = 0 := ι_injective_of_free Q' <| by
    rw [map_smul, show (2 * a + c) - 1 = (a + c) - (1 - a) by ring, sub_smul, hw, sub_self,
      map_zero]
  exact sub_eq_zero.mp (by simpa [e'₀] using congrArg (b'.coord (.inl ⟨0, hm⟩)) h0)

/-- Dickson scalar equations: for any symplectic polar basis `b` (`0 < m`) and any `g ∈ O(Q)` whose
even Clifford action sends `z = casimirArf` to `a · 1 + c • z`, one has `2 * a + c = 1` and
`(a - a ^ 2) * (1 - 4 * arfScalar) = 0`. -/
theorem dickson_scalar_relations {Q : QuadraticForm R M} (hm : 0 < m)
    (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)))
    (g : TauCeti.QuadraticMap.orthogonalGroup Q) {a c : R}
    (hg : evenEquivOfIsometry (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q g)
        (casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) =
      algebraMap R (even Q) a +
        c • casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) :
    2 * a + c = 1 ∧
      (a - a ^ 2) * (1 - 4 * arfScalar Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) = 0 := by
  let _ : Module.Free R M := Module.Free.of_basis b
  let z := casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))
  let Δ := arfScalar Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))
  let φ := TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q g
  have h2ac := isometryEquiv_intertwine_scalar hm b hb b hb φ hg
  set z' : even Q := evenEquivOfIsometry φ z
  have hz'_star : z' = etaleStar (algebraMap R (even Q) a) z := by
    rw [hg, eq_sub_of_add_eq' h2ac, etaleStar_def, sub_smul, one_smul, mul_smul, two_smul, two_mul,
      Algebra.smul_def, add_sub_assoc]
  have ha_sq : (algebraMap R (even Q) a) ^ 2 - algebraMap R (even Q) a +
      algebraMap R (even Q) (a - a ^ 2) = 0 := by
    rw [← map_pow, ← map_sub, ← map_add]
    exact (congrArg (algebraMap R (even Q)) (by ring : a ^ 2 - a + (a - a ^ 2) = 0)).trans
      (map_zero _)
  have hz_sq := casimirArf_sq_sub_self hb
  have hz'_sq2 := etaleStar_sq_sub_self (Algebra.commutes a z) ha_sq hz_sq
  rw [← hz'_star] at hz'_sq2
  have hz'_sq1 : z' ^ 2 - z' + algebraMap R (even Q) Δ = 0 := by
    simpa [z'] using congrArg (evenEquivOfIsometry φ) hz_sq
  have hdiff : algebraMap R (even Q) (arfDiscrOp (a - a ^ 2) Δ - Δ) = 0 := by
    rw [map_sub]
    calc algebraMap R (even Q) (arfDiscrOp (a - a ^ 2) Δ) - algebraMap R (even Q) Δ
        = (z' ^ 2 - z' + algebraMap R (even Q) (arfDiscrOp (a - a ^ 2) Δ)) -
            (z' ^ 2 - z' + algebraMap R (even Q) Δ) := by abel
      _ = 0 := by rw [hz'_sq2, hz'_sq1, sub_self]
  have hscal : arfDiscrOp (a - a ^ 2) Δ - Δ = 0 := by
    have hval := congrArg (Subtype.val : even Q → CliffordAlgebra Q) hdiff
    simp only [Subalgebra.coe_algebraMap, ZeroMemClass.coe_zero] at hval
    exact algebraMap_injective_of_free Q (hval.trans (map_zero _).symm)
  exact ⟨h2ac, by simp only [arfDiscrOp_def] at hscal; linear_combination hscal⟩

end CharTwoAndReflection

section DicksonDomain

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  {Q : QuadraticForm R M}

/-- Over an integral domain `R` with symplectic polar basis `b` (`0 < m`), `1 - 4 * arfScalar ≠ 0`,
and `Subalgebra.center R (even Q) = Algebra.adjoin R {casimirArf}`, every `g ∈ O(Q)` either fixes
`casimirArf` or sends it to `1 - casimirArf` (and `casimirArf ≠ 1 - casimirArf`). -/
theorem dickson_dichotomy {m : ℕ} (hm : 0 < m)
    (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)))
    (hΔ : 1 - 4 * arfScalar Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) ≠ 0)
    (hcenter : Subalgebra.center R (even Q) =
      Algebra.adjoin R
        ({casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))} : Set (even Q))) :
    let z := casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))
    z ≠ 1 - z ∧
      ∀ g : TauCeti.QuadraticMap.orthogonalGroup Q,
        evenEquivOfIsometry (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q g) z = z ∨
          evenEquivOfIsometry (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q g) z =
            1 - z := by
  intro z
  have hind := linearIndependent_one_casimirArf hm b hb
  refine ⟨fun heq ↦ ?_, fun g ↦ ?_⟩
  · have hlin : (-1 : R) • (1 : even Q) + (2 : R) • z = 0 := by
      rw [two_smul, neg_one_smul]
      calc -(1 : even Q) + (z + z) = z - (1 - z) := by abel
        _ = 0 := sub_eq_zero.mpr heq
    have hc := Fintype.linearIndependent_iff.mp hind ![-1, 2]
      (by simpa [Fin.sum_univ_two] using hlin)
    exact one_ne_zero (neg_eq_zero.mp (hc 0))
  · let ψ := evenEquivOfIsometry (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q g)
    have hψz : ψ z ∈ Algebra.adjoin R ({z} : Set (even Q)) := by
      rw [← hcenter, Subalgebra.mem_center_iff]; intro u
      rw [← ψ.apply_symm_apply u, ← map_mul, ← map_mul,
        Subalgebra.mem_center_iff.mp (casimirArf_mem_center b hb) (ψ.symm u)]
    obtain ⟨a, c, hac⟩ := adjoin_singleton_quadratic_mem (casimirArf_sq_sub_self hb) hψz
    obtain ⟨h2ac, hprod⟩ := dickson_scalar_relations hm b hb g hac
    have ha_root : a * (1 - a) = 0 := by linear_combination (mul_eq_zero.mp hprod).resolve_right hΔ
    rcases mul_eq_zero.mp ha_root with rfl | ha1
    · left; have hc1 : c = 1 := by linear_combination h2ac
      subst hc1; simpa using hac
    · right; have ha_one : a = 1 := (sub_eq_zero.mp ha1).symm; subst ha_one
      have hc_neg1 : c = -1 := by linear_combination h2ac
      subst hc_neg1; simpa [sub_eq_add_neg] using hac

/-- Bundled Dickson orientation homomorphism `orthogonalGroup Q →* Multiplicative (ZMod 2)` over an
integral domain `R` whenever `1 - 4 * arfScalar ≠ 0` and
`Subalgebra.center R (even Q) = Algebra.adjoin R {casimirArf}` (`0 < m`). -/
noncomputable def dicksonHomOfCenter {m : ℕ} (hm : 0 < m)
    (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)))
    (hΔ : 1 - 4 * arfScalar Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) ≠ 0)
    (hcenter : Subalgebra.center R (even Q) =
      Algebra.adjoin R
        ({casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))} : Set (even Q))) :
    TauCeti.QuadraticMap.orthogonalGroup Q →* Multiplicative (ZMod 2) where
  toFun g := by
    classical
    exact Multiplicative.ofAdd <|
      if evenEquivOfIsometry (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q g)
          (casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) =
        casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))
      then 0 else 1
  map_one' := by
    have h1 : TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q 1 =
        QuadraticMap.IsometryEquiv.refl Q :=
      DFunLike.coe_injective (funext fun _ ↦ by simp)
    simp [h1]
  map_mul' g₁ g₂ := by
    classical
    obtain ⟨hz_neq, hdich⟩ := dickson_dichotomy hm b hb hΔ hcenter
    set z := casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))
    let e₁ := TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q g₁
    let e₂ := TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q g₂
    let e₁₂ := TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q (g₁ * g₂)
    have hmul : evenEquivOfIsometry e₁₂ z = evenEquivOfIsometry e₁ (evenEquivOfIsometry e₂ z) := by
      have htrans : e₁₂ = e₂.trans e₁ := DFunLike.coe_injective (funext fun _ ↦ by
        simp [e₁₂, e₁, e₂])
      rw [htrans, ← evenEquivOfIsometry_trans, AlgEquiv.trans_apply]
    change Multiplicative.ofAdd (if evenEquivOfIsometry e₁₂ z = z then 0 else 1) =
      Multiplicative.ofAdd (if evenEquivOfIsometry e₁ z = z then 0 else 1) *
        Multiplicative.ofAdd (if evenEquivOfIsometry e₂ z = z then 0 else 1)
    rw [← ofAdd_add]; congr 1
    rcases hdich g₁ with h1 | h1 <;> rcases hdich g₂ with h2 | h2
    · have h12 : evenEquivOfIsometry e₁₂ z = z := by rw [hmul, h2, h1]
      rw [ite_eq_left h12, ite_eq_left h1, ite_eq_left h2, add_zero]
    · have h12 : evenEquivOfIsometry e₁₂ z = 1 - z := by rw [hmul, h2, map_sub, map_one, h1]
      have hn12 : evenEquivOfIsometry e₁₂ z ≠ z := by rw [h12]; exact hz_neq.symm
      have hn2 : evenEquivOfIsometry e₂ z ≠ z := by rw [h2]; exact hz_neq.symm
      rw [ite_eq_right hn12, ite_eq_left h1, ite_eq_right hn2, zero_add]
    · have h12 : evenEquivOfIsometry e₁₂ z = 1 - z := by rw [hmul, h2, h1]
      have hn12 : evenEquivOfIsometry e₁₂ z ≠ z := by rw [h12]; exact hz_neq.symm
      have hn1 : evenEquivOfIsometry e₁ z ≠ z := by rw [h1]; exact hz_neq.symm
      rw [ite_eq_right hn12, ite_eq_right hn1, ite_eq_left h2, add_zero]
    · have h12 : evenEquivOfIsometry e₁₂ z = z := by
        rw [hmul, h2, map_sub, map_one, h1, sub_sub_cancel]
      have hn1 : evenEquivOfIsometry e₁ z ≠ z := by rw [h1]; exact hz_neq.symm
      have hn2 : evenEquivOfIsometry e₂ z ≠ z := by rw [h2]; exact hz_neq.symm
      rw [ite_eq_left h12, ite_eq_right hn1, ite_eq_right hn2]; decide

/-- Defining characterization of `dicksonHomOfCenter`: `1` (`Multiplicative.ofAdd 0`) iff `g` fixes
`casimirArf`. -/
theorem dicksonHomOfCenter_eq_one_iff {m : ℕ} (hm : 0 < m)
    (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)))
    (hΔ : 1 - 4 * arfScalar Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) ≠ 0)
    (hcenter : Subalgebra.center R (even Q) =
      Algebra.adjoin R
        ({casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))} : Set (even Q)))
    (g : TauCeti.QuadraticMap.orthogonalGroup Q) :
    dicksonHomOfCenter hm b hb hΔ hcenter g = 1 ↔
      evenEquivOfIsometry (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q g)
        (casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) =
      casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) := by
  dsimp [dicksonHomOfCenter]; split_ifs with h <;> simp [h]

/-- Every orthogonal reflection `reflectionOrthogonal Q u` (`Q(u) ∈ Rˣ`) maps to the generator
`Multiplicative.ofAdd 1` under `dicksonHomOfCenter`. -/
@[simp, grind =]
theorem dicksonHomOfCenter_reflectionOrthogonal {m : ℕ} (hm : 0 < m)
    (b : Module.Basis (Fin m ⊕ Fin m) R M)
    (hb : Q.IsSymplecticPolarFrame (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)))
    (hΔ : 1 - 4 * arfScalar Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) ≠ 0)
    (hcenter : Subalgebra.center R (even Q) =
      Algebra.adjoin R
        ({casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))} : Set (even Q)))
    (u : M) [Invertible (Q u)] :
    dicksonHomOfCenter hm b hb hΔ hcenter (TauCeti.QuadraticMap.reflectionOrthogonal Q u) =
      Multiplicative.ofAdd 1 := by
  obtain ⟨hz_neq, _⟩ := dickson_dichotomy hm b hb hΔ hcenter
  have hrefl := evenEquivOfIsometry_reflection_casimirArf hb (span_symplectic_basis b) u
  have hne : evenEquivOfIsometry
      (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q
        (TauCeti.QuadraticMap.reflectionOrthogonal Q u))
      (casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i))) ≠
      casimirArf Q (fun i ↦ b (.inl i)) (fun i ↦ b (.inr i)) := by
    rw [hrefl]; exact hz_neq.symm
  dsimp [dicksonHomOfCenter]; rw [ite_eq_right hne]

end DicksonDomain

section Witnesses

/-- Concrete witness over `ZMod 2`: the Casimir–Arf element of `zmod2HyperbolicForm` satisfies
`z ^ 2 = z` (`arfScalar = 0`) and is nonzero (`z ≠ 0`), whereas `zmod2AnisotropicForm` has
`arfScalar = 1` (`z ^ 2 - z + 1 = 0`). -/
theorem arfScalar_zmod2_witnesses :
    arfScalar QuadraticForm.zmod2HyperbolicForm
        (fun i ↦ QuadraticForm.zmod2Fin2Basis (.inl i))
        (fun i ↦ QuadraticForm.zmod2Fin2Basis (.inr i)) = 0 ∧
      arfScalar QuadraticForm.zmod2AnisotropicForm
        (fun i ↦ QuadraticForm.zmod2Fin2Basis (.inl i))
        (fun i ↦ QuadraticForm.zmod2Fin2Basis (.inr i)) = 1 ∧
      casimirArf QuadraticForm.zmod2HyperbolicForm
        (fun i ↦ QuadraticForm.zmod2Fin2Basis (.inl i))
        (fun i ↦ QuadraticForm.zmod2Fin2Basis (.inr i)) ≠ 0 := by
  refine ⟨by simp, by simp, ?_⟩
  intro h0
  have hli := linearIndependent_one_casimirArf Nat.one_pos QuadraticForm.zmod2Fin2Basis
    QuadraticForm.isSymplecticPolarFrame_zmod2HyperbolicForm
  exact hli.ne_zero (1 : Fin 2) h0

end Witnesses

end CliffordAlgebra
