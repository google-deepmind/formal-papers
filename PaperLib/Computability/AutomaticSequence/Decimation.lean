module

public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.Computability.AutomaticSequence.Kernel

import PaperLib.Computability.AutomaticSequence.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Algebraic.Integral
import TauCeti.Computability.AutomaticSequence.PowerBase
import TauCeti.RingTheory.PowerSeries.Automatic
import TauCeti.RingTheory.PowerSeries.Christol

/-!
# Arithmetic Shifts, Affine Decimations, Upsampling, and Finite-Field Convolutions

This module develops index transformations and algebraic power-series closure properties of
`k`-automatic sequences on top of `TauCeti.Computability.AutomaticSequence` and
`PaperLib.Computability.AutomaticSequence.Basic`:

- **Forward shifts, padded backward shifts, and translation invariance**: the `k`-kernel of the
  unit left shift `n ↦ a (n + 1)` is contained in `kernel k a ∪ S '' kernel k a`, the `k`-kernel
  of the unit right-padded shift `shiftRightPad 1 x₀ a` is contained in
  `kernel k a ∪ shiftRightPad 1 x₀ '' kernel k a`, and in every nonzero base `k` both
  `shiftRightPad c x₀ a`, `n ↦ a (n + c)`, and `n ↦ a (n - c)` are `k`-automatic if and only if `a`
  is `k`-automatic.
- **Arbitrary affine decimations**: for every positive stride `m` and shift `c`, every element of
  `kernel k (fun n ↦ a (m * n + c))` has the form `n ↦ b (m * n + j)` with `b ∈ kernel k a` and
  `j < m + c`; together with unary-automaton iteration at `k = 1` and constant sequences at
  `m = 0`, `n ↦ a (m * n + c)` is `k`-automatic for all `m, c : ℕ` whenever `a` is `k`-automatic.
- **Residue-class synthesis and radix upsampling**: in every nonzero base `k`, `a` is `k`-automatic
  if and only if every `k ^ e`-decimation `n ↦ a (k ^ e * n + r)` (`r < k ^ e`) is `k`-automatic,
  and for `r₀ < k ^ e` the upsampled sequence `upsample (k ^ e) r₀ z a` is `k`-automatic if and
  only if `a` is `k`-automatic.
- **Christol equivalence in prime characteristic, Cauchy convolutions, and power-series
  reciprocals**: over a finite field `K` of characteristic `p`, `p`-automaticity coincides with
  `|K|`-automaticity and characterizes algebraicity of generating power series over `K[X]`;
  consequently, `p`-automatic and `|K|`-automatic sequences over `K` are closed under Cauchy
  convolution `cauchyConv` and under multiplicative inversion of formal power series with nonzero
  constant term (in sharp contrast to `ℤ`, where the Cauchy square of the constant sequence `1` is
  not `2`-automatic).

## Main declarations

- `TauCeti.kernel_add_one_subset`, `TauCeti.IsAutomatic.comp_add_one`,
  `TauCeti.IsAutomatic.comp_add_right`, `TauCeti.IsAutomatic.comp_add_left`,
  `TauCeti.isAutomatic_comp_add_right_iff`, `TauCeti.isAutomatic_comp_add_left_iff`: kernel
  inclusion and two-way automaticity invariance under forward index translations.
- `TauCeti.shiftRightPad`, `TauCeti.kernel_shiftRightPad_one_subset`,
  `TauCeti.IsAutomatic.shiftRightPad`, `TauCeti.isAutomatic_shiftRightPad_iff`,
  `TauCeti.IsAutomatic.comp_sub`, `TauCeti.isAutomatic_comp_sub_iff`: right-padded backward shifts
  and truncating-subtraction shifts.
- `TauCeti.kernel_comp_mul_add_subset`, `TauCeti.IsAutomatic.comp_mul_add`,
  `TauCeti.IsAutomatic.comp_mul_left`, `TauCeti.IsAutomatic.comp_mul_right`: kernel control for
  positive strides and automaticity under arbitrary affine index maps.
- `TauCeti.kernel_eq_singleton_union_biUnion`,
  `TauCeti.isAutomatic_iff_forall_comp_pow_mul_add`,
  `TauCeti.isAutomatic_iff_forall_comp_mul_add`, `TauCeti.upsample`,
  `TauCeti.isAutomatic_upsample_pow_iff`, `TauCeti.isAutomatic_upsample_iff`: residue-class
  synthesis and radix-power upsampling equivalences.
- `TauCeti.isAutomatic_char_iff_card`, `PowerSeries.isAlgebraic_iff_isAutomatic_coeff`,
  `PowerSeries.isAlgebraic_iff_isAutomatic_char_coeff`, `TauCeti.cauchyConv`,
  `PowerSeries.coeff_mul_eq_cauchyConv`, `TauCeti.IsAutomatic.cauchyConv_card`,
  `TauCeti.IsAutomatic.cauchyConv_char`, `PowerSeries.isAlgebraic_inv_iff`,
  `PowerSeries.isAutomatic_coeff_inv_iff`, `PowerSeries.isAutomatic_char_coeff_inv_iff`,
  `TauCeti.IsAutomatic.exists_units_mk_inv_card`,
  `TauCeti.IsAutomatic.exists_units_mk_inv_char`: characteristic-`p` Christol equivalence, Cauchy
  convolution closure, and unit reciprocal closure over finite fields.

## References

* Zhi-Xiong Wen, Wen Wu, Jie-Meng Zhang, *On the regular sum-free sets*, arXiv:1405.6493 (2014)
  (source licensed under CC BY 3.0).
-/

public section

open Polynomial
open scoped PowerSeries

namespace TauCeti

/-! ### Unary automaton helpers and base congruence -/

section BaseHelpers

variable {Δ : Type*}

/-- Equal nonzero radices determine the exact same class of automatic sequences. -/
theorem isAutomatic_congr_base {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂] (hk : k₁ = k₂) {a : ℕ → Δ} :
    IsAutomatic k₁ a ↔ IsAutomatic k₂ a := by
  subst hk
  rfl

private lemma evalFrom_replicate_fin_one {σ : Type*} (M : DFAO (Fin 1) σ Δ) (q : σ) (n : ℕ) :
    M.evalFrom q (List.replicate n (0 : Fin 1)) = (fun s ↦ M.step s 0)^[n] q := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, DFAO.evalFrom_cons, ih, Function.iterate_succ_apply]

private lemma isAutomatic_one_comp_mul_add {a : ℕ → Δ} (ha : IsAutomatic 1 a) (m c : ℕ) :
    IsAutomatic 1 fun n ↦ a (m * n + c) := by
  obtain ⟨σ, _, M, hM⟩ := isAutomatic_iff.mp ha
  let f : σ → σ := fun s ↦ M.step s 0
  let M' : DFAO (Fin 1) σ Δ :=
    { step := fun q _ ↦ f^[m] q
      start := f^[c] M.start
      output := M.output }
  convert M'.isAutomatic with n
  have hdig : ∀ t, (Nat.digits 1 t).map (Fin.ofNat 1) = List.replicate t (0 : Fin 1) := by
    intro t
    simp [Nat.digits_one]
  rw [hM, hdig, hdig, DFAO.eval_eq_evalFrom, DFAO.eval_eq_evalFrom,
    evalFrom_replicate_fin_one, evalFrom_replicate_fin_one]
  change M.output (f^[m * n + c] M.start) = M.output ((f^[m])^[n] (f^[c] M.start))
  rw [← Function.iterate_mul, Function.iterate_add_apply]

private lemma isAutomatic_one_shiftRightPad_one (x₀ : Δ) {a : ℕ → Δ} (ha : IsAutomatic 1 a) :
    IsAutomatic 1 fun n ↦ if n < 1 then x₀ else a (n - 1) := by
  obtain ⟨σ, _, M, hM⟩ := isAutomatic_iff.mp ha
  let M' : DFAO (Fin 1) (Option σ) Δ :=
    { step := fun q d ↦ match q with
        | none => some M.start
        | some s => some (M.step s d)
      start := none
      output := fun q ↦ match q with
        | none => x₀
        | some s => M.output s }
  have heval : ∀ (s : σ) (w : List (Fin 1)), M'.evalFrom (some s) w = some (M.evalFrom s w) := by
    intro s w
    induction w generalizing s with
    | nil => simp
    | cons d w ih =>
      rw [DFAO.evalFrom_cons, DFAO.evalFrom_cons]
      exact ih (M.step s d)
  convert M'.isAutomatic with n
  cases n with
  | zero => simp [M']
  | succ m =>
    have hdig : (Nat.digits 1 (m + 1)).map (Fin.ofNat 1) =
        (0 : Fin 1) :: (Nat.digits 1 m).map (Fin.ofNat 1) := by
      simp [Nat.digits_one, List.replicate_succ]
    simp only [Nat.not_lt.mpr (Nat.le_add_left 1 m), ite_false, Nat.add_sub_cancel, hM, hdig,
      DFAO.eval_cons]
    have hstart : M'.step M'.start 0 = some M.start := rfl
    rw [hstart, heval, DFAO.eval_eq_evalFrom]

end BaseHelpers

/-! ### Forward shifts, right-padded backward shifts, and translation invariance -/

section Shifts

variable {Δ : Type*}

/-- Every element of the `k`-kernel of the unit forward shift `n ↦ a (n + 1)` belongs either to
`kernel k a` or to the unit-shift image `(fun b n ↦ b (n + 1)) '' kernel k a`. -/
theorem kernel_add_one_subset {k : ℕ} (a : ℕ → Δ) :
    kernel k (fun n ↦ a (n + 1)) ⊆ kernel k a ∪ (fun b n ↦ b (n + 1)) '' kernel k a := by
  intro g hg
  obtain ⟨e, r, hr, rfl⟩ := mem_kernel.mp hg
  by_cases hlt : r + 1 < k ^ e
  · exact Or.inl (mem_kernel.mpr ⟨e, r + 1, hlt, funext fun n ↦ congrArg a (by omega)⟩)
  · have heq : r + 1 = k ^ e := by omega
    have hpos : 0 < k ^ e := by omega
    refine Or.inr ⟨fun n ↦ a (k ^ e * n), mem_kernel.mpr ⟨e, 0, hpos, by simp⟩, ?_⟩
    funext n
    exact congrArg a (by rw [mul_add, mul_one, ← heq, add_assoc])

/-- Right-shifts a sequence `a : ℕ → Δ` by `c` positions, padding indices `0, ..., c - 1` with
`x₀`. -/
def shiftRightPad (c : ℕ) (x₀ : Δ) (a : ℕ → Δ) (n : ℕ) : Δ :=
  if n < c then x₀ else a (n - c)

/-- Definitional unfolding of `shiftRightPad`. -/
theorem shiftRightPad_def (c : ℕ) (x₀ : Δ) (a : ℕ → Δ) (n : ℕ) :
    shiftRightPad c x₀ a n = if n < c then x₀ else a (n - c) :=
  (rfl)

/-- Shifting right by $0$ with padding leaves any sequence unchanged. -/
@[simp, grind =]
theorem shiftRightPad_zero (x₀ : Δ) (a : ℕ → Δ) :
    shiftRightPad 0 x₀ a = a := by
  funext n
  simp [shiftRightPad_def]

/-- Below the shift threshold $c$, `shiftRightPad c x₀ a` evaluates to the padding value $x_0$. -/
@[grind =]
theorem shiftRightPad_of_lt {c n : ℕ} (h : n < c) (x₀ : Δ) (a : ℕ → Δ) :
    shiftRightPad c x₀ a n = x₀ :=
  ite_eq_left h

/-- At or above the shift threshold $c$, `shiftRightPad c x₀ a n` equals $a(n - c)$. -/
@[grind =]
theorem shiftRightPad_of_le {c n : ℕ} (h : c ≤ n) (x₀ : Δ) (a : ℕ → Δ) :
    shiftRightPad c x₀ a n = a (n - c) :=
  ite_eq_right (Nat.not_lt.mpr h)

/-- Evaluating `shiftRightPad c x₀ a` at $n + c$ recovers $a(n)$. -/
@[simp, grind =]
theorem shiftRightPad_add_right (c : ℕ) (x₀ : Δ) (a : ℕ → Δ) (n : ℕ) :
    shiftRightPad c x₀ a (n + c) = a n := by
  rw [shiftRightPad_of_le (Nat.le_add_left c n), Nat.add_sub_cancel]

/-- Evaluating `shiftRightPad c x₀ a` at $c + n$ recovers $a(n)$. -/
@[simp, grind =]
theorem shiftRightPad_add_left (c : ℕ) (x₀ : Δ) (a : ℕ → Δ) (n : ℕ) :
    shiftRightPad c x₀ a (c + n) = a n := by
  rw [add_comm, shiftRightPad_add_right]

/-- Composing right-padded shifts with the same padding value adds the shift lengths. -/
theorem shiftRightPad_add (c d : ℕ) (x₀ : Δ) (a : ℕ → Δ) :
    shiftRightPad (c + d) x₀ a = shiftRightPad c x₀ (shiftRightPad d x₀ a) := by
  funext n
  simp only [shiftRightPad_def]
  by_cases hc : n < c
  · have hcd : n < c + d := by omega
    simp [hc, hcd]
  · by_cases hcd : n < c + d
    · have hsub : n - c < d := by omega
      simp [hc, hcd, hsub]
    · have hsub : ¬ n - c < d := by omega
      simp [hc, hcd, hsub, Nat.sub_sub]

/-- Right-padding by `c + 1` steps equals applying `shiftRightPad 1 x₀` after
`shiftRightPad c x₀`. -/
theorem shiftRightPad_succ (c : ℕ) (x₀ : Δ) (a : ℕ → Δ) :
    shiftRightPad (c + 1) x₀ a = shiftRightPad 1 x₀ (shiftRightPad c x₀ a) := by
  rw [add_comm c 1, shiftRightPad_add]

/-- For every nonzero radix `k`, every element of the `k`-kernel of `shiftRightPad 1 x₀ a` belongs
either to `kernel k a` or to `shiftRightPad 1 x₀ '' kernel k a`. -/
theorem kernel_shiftRightPad_one_subset {k : ℕ} [NeZero k] (x₀ : Δ) (a : ℕ → Δ) :
    kernel k (shiftRightPad 1 x₀ a) ⊆ kernel k a ∪ shiftRightPad 1 x₀ '' kernel k a := by
  intro g hg
  obtain ⟨e, r, hr, rfl⟩ := mem_kernel.mp hg
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · have hkpos : 0 < k ^ e := pow_pos (NeZero.pos k) e
    refine Or.inr ⟨fun m ↦ a (k ^ e * m + (k ^ e - 1)),
      mem_kernel.mpr ⟨e, k ^ e - 1, by omega, rfl⟩, ?_⟩
    funext n
    cases n with
    | zero => simp [shiftRightPad_def]
    | succ m =>
      have hidx : k ^ e * (m + 1) + 0 = (k ^ e * m + (k ^ e - 1)) + 1 := by
        rw [mul_add, mul_one]
        omega
      rw [hidx, shiftRightPad_add_right, shiftRightPad_add_right]
  · refine Or.inl (mem_kernel.mpr ⟨e, r - 1, by omega, ?_⟩)
    funext n
    have hidx : k ^ e * n + r = (k ^ e * n + (r - 1)) + 1 := by omega
    rw [hidx, shiftRightPad_add_right]

section ShiftAutomaticity

variable {k : ℕ} [NeZero k] {a : ℕ → Δ}

/-- Shifting a `k`-automatic sequence forward by one position preserves `k`-automaticity in every
nonzero base `k`. -/
theorem IsAutomatic.comp_add_one (ha : IsAutomatic k a) :
    IsAutomatic k fun n ↦ a (n + 1) := by
  obtain rfl | hk : k = 1 ∨ 2 ≤ k := by
    have := NeZero.ne k
    omega
  · simpa using isAutomatic_one_comp_mul_add ha 1 1
  · refine isAutomatic_of_finite_kernel hk <|
      (ha.finite_kernel.union (ha.finite_kernel.image fun b n ↦ b (n + 1))).subset
        (kernel_add_one_subset a)

/-- Translating a `k`-automatic sequence forward by `c` positions preserves `k`-automaticity. -/
theorem IsAutomatic.comp_add_right (ha : IsAutomatic k a) (c : ℕ) :
    IsAutomatic k fun n ↦ a (n + c) := by
  induction c with
  | zero => simpa using ha
  | succ c ih =>
    simpa [Nat.add_assoc, Nat.add_comm 1 c] using ih.comp_add_one

/-- Left-added index translation `n ↦ a (c + n)` preserves `k`-automaticity. -/
theorem IsAutomatic.comp_add_left (ha : IsAutomatic k a) (c : ℕ) :
    IsAutomatic k fun n ↦ a (c + n) := by
  simpa [Nat.add_comm c] using ha.comp_add_right c

/-- Right-shifting and padding a `k`-automatic sequence by `c` positions preserves `k`-automaticity
in every nonzero base `k`. -/
theorem IsAutomatic.shiftRightPad (ha : IsAutomatic k a) (c : ℕ) (x₀ : Δ) :
    IsAutomatic k (TauCeti.shiftRightPad c x₀ a) := by
  have h1 : ∀ {b : ℕ → Δ}, IsAutomatic k b → IsAutomatic k (TauCeti.shiftRightPad 1 x₀ b) := by
    intro b hb
    obtain rfl | hk : k = 1 ∨ 2 ≤ k := by
      have := NeZero.ne k
      omega
    · exact isAutomatic_one_shiftRightPad_one x₀ hb
    · refine isAutomatic_of_finite_kernel hk <|
        (hb.finite_kernel.union (hb.finite_kernel.image (TauCeti.shiftRightPad 1 x₀))).subset
          (kernel_shiftRightPad_one_subset x₀ b)
  induction c with
  | zero => simpa using ha
  | succ c ih =>
    rw [shiftRightPad_succ]
    exact h1 ih

/-- In every nonzero base `k`, the right-padded backward shift `shiftRightPad c x₀ a` is
`k`-automatic if and only if `a` is `k`-automatic. -/
@[simp]
theorem isAutomatic_shiftRightPad_iff (c : ℕ) (x₀ : Δ) :
    IsAutomatic k (shiftRightPad c x₀ a) ↔ IsAutomatic k a := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ha.shiftRightPad c x₀⟩
  simpa using h.comp_add_right c

/-- Precomposing a `k`-automatic sequence with truncating subtraction `n ↦ n - c` preserves
`k`-automaticity. -/
theorem IsAutomatic.comp_sub (ha : IsAutomatic k a) (c : ℕ) :
    IsAutomatic k fun n ↦ a (n - c) :=
  (isAutomatic_congr_of_eventually_eq (N := c) fun _ hn ↦
    shiftRightPad_of_le hn (a 0) a).mp (ha.shiftRightPad c (a 0))

/-- In every nonzero base `k`, `n ↦ a (n - c)` is `k`-automatic if and only if `a` is
`k`-automatic. -/
@[simp]
theorem isAutomatic_comp_sub_iff (c : ℕ) :
    IsAutomatic k (fun n ↦ a (n - c)) ↔ IsAutomatic k a :=
  ⟨fun h ↦ by simpa using h.comp_add_right c, fun ha ↦ ha.comp_sub c⟩

/-- In every nonzero base `k`, the forward translate `n ↦ a (n + c)` is `k`-automatic if and only
if `a` is `k`-automatic. -/
@[simp]
theorem isAutomatic_comp_add_right_iff (c : ℕ) :
    IsAutomatic k (fun n ↦ a (n + c)) ↔ IsAutomatic k a := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ha.comp_add_right c⟩
  exact (isAutomatic_congr_of_eventually_eq (N := c) fun n hn ↦
    congrArg a (Nat.sub_add_cancel hn)).mp (h.comp_sub c)

/-- In every nonzero base `k`, `n ↦ a (c + n)` is `k`-automatic if and only if `a` is
`k`-automatic. -/
@[simp]
theorem isAutomatic_comp_add_left_iff (c : ℕ) :
    IsAutomatic k (fun n ↦ a (c + n)) ↔ IsAutomatic k a := by
  simp_rw [Nat.add_comm c]
  exact isAutomatic_comp_add_right_iff c

end ShiftAutomaticity

end Shifts

/-! ### Arbitrary affine decimations -/

section AffineDecimation

variable {Δ : Type*}

/-- For any radix `k`, positive stride `0 < m`, and shift `c`, every element of the `k`-kernel of
`n ↦ a (m * n + c)` has the form `n ↦ b (m * n + j)` for some `b ∈ kernel k a` and `j < m + c`. -/
theorem kernel_comp_mul_add_subset {k m : ℕ} (hm : 0 < m) (c : ℕ) (a : ℕ → Δ) :
    kernel k (fun n ↦ a (m * n + c)) ⊆
      {g | ∃ b ∈ kernel k a, ∃ j < m + c, g = fun n ↦ b (m * n + j)} := by
  refine kernel_subset_of_mem_of_forall ⟨a, self_mem_kernel k a, c, by omega, rfl⟩ ?_
  rintro _ ⟨b, hb, j, hj, rfl⟩ d hd
  have hk : 0 < k := by omega
  have hlt : m * d + j < (m + c) * k :=
    calc
      m * d + j < m * d + (m + c) := Nat.add_lt_add_left hj (m * d)
      _ = m * (d + 1) + c := by ring
      _ ≤ m * k + k * c := Nat.add_le_add (Nat.mul_le_mul_left m hd) (Nat.le_mul_of_pos_left c hk)
      _ = (m + c) * k := by ring
  refine ⟨fun t ↦ b (k * t + (m * d + j) % k),
    kernel_subset hb (apply_mul_add_mem_kernel (Nat.mod_lt _ hk)),
    (m * d + j) / k, (Nat.div_lt_iff_lt_mul hk).mpr hlt, ?_⟩
  funext n
  apply congrArg b
  calc
    m * (k * n + d) + j = m * k * n + (m * d + j) := by ring
    _ = m * k * n + (k * ((m * d + j) / k) + (m * d + j) % k) := by rw [Nat.div_add_mod]
    _ = k * (m * n + (m * d + j) / k) + (m * d + j) % k := by ring

section AffineAutomaticity

variable {k : ℕ} [NeZero k] {a : ℕ → Δ}

/-- Precomposing a `k`-automatic sequence with any affine map `n ↦ m * n + c` (`m, c : ℕ`)
preserves `k`-automaticity in every nonzero base `k`. -/
theorem IsAutomatic.comp_mul_add (ha : IsAutomatic k a) (m c : ℕ) :
    IsAutomatic k fun n ↦ a (m * n + c) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using isAutomatic_const (k := k) (a c)
  · obtain rfl | hk : k = 1 ∨ 2 ≤ k := by
      have := NeZero.ne k
      omega
    · exact isAutomatic_one_comp_mul_add ha m c
    · have := ha.finite_kernel.to_subtype
      let F : kernel k a × Fin (m + c) → ℕ → Δ := fun p n ↦ p.1.val (m * n + p.2.val)
      refine isAutomatic_of_finite_kernel hk ((Set.finite_range F).subset ?_)
      intro g hg
      obtain ⟨b, hb, j, hj, rfl⟩ := kernel_comp_mul_add_subset hm c a hg
      exact ⟨(⟨b, hb⟩, ⟨j, hj⟩), rfl⟩

/-- Precomposing a `k`-automatic sequence with left multiplication `n ↦ m * n` preserves
`k`-automaticity. -/
theorem IsAutomatic.comp_mul_left (ha : IsAutomatic k a) (m : ℕ) :
    IsAutomatic k fun n ↦ a (m * n) := by
  simpa using ha.comp_mul_add m 0

/-- Precomposing a `k`-automatic sequence with right multiplication `n ↦ n * m` preserves
`k`-automaticity. -/
theorem IsAutomatic.comp_mul_right (ha : IsAutomatic k a) (m : ℕ) :
    IsAutomatic k fun n ↦ a (n * m) := by
  simp_rw [Nat.mul_comm _ m]
  exact ha.comp_mul_left m

end AffineAutomaticity

end AffineDecimation

/-! ### Synthesis from radix-power decimations and radix upsampling -/

section SynthesisAndUpsampling

variable {Δ : Type*}

/-- For every radix `k`, the `k`-kernel of `a` decomposes as `{a}` together with the union of the
`k`-kernels of the residue-class decimations `n ↦ a (k * n + r)` for `r < k`. -/
theorem kernel_eq_singleton_union_biUnion (k : ℕ) (a : ℕ → Δ) :
    kernel k a = {a} ∪ ⋃ r < k, kernel k (fun n ↦ a (k * n + r)) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro b hb
    obtain ⟨m, s, hs, rfl⟩ := mem_kernel.mp hb
    cases m with
    | zero =>
      obtain rfl : s = 0 := by simpa using hs
      exact Or.inl (by simp)
    | succ m' =>
      have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hs
      have hq : s / k < k ^ m' :=
        (Nat.div_lt_iff_lt_mul hk).mpr (by simpa [pow_succ] using hs)
      refine Or.inr
        (Set.mem_iUnion₂.mpr ⟨s % k, Nat.mod_lt s hk, mem_kernel.mpr ⟨m', s / k, hq, ?_⟩⟩)
      funext n
      apply congrArg a
      calc
        k ^ (m' + 1) * n + s = k * k ^ m' * n + (k * (s / k) + s % k) := by
          rw [pow_succ', Nat.div_add_mod]
        _ = k * (k ^ m' * n + s / k) + s % k := by ring
  · rintro b (hb | hb)
    · rw [Set.mem_singleton_iff.mp hb]
      exact self_mem_kernel k a
    · obtain ⟨r, hr, hbr⟩ := Set.mem_iUnion₂.mp hb
      exact kernel_subset (apply_mul_add_mem_kernel hr) hbr

/-- **Residue-class synthesis of automatic sequences.** In every nonzero base `k` and for every
exponent `e : ℕ`, a sequence `a : ℕ → Δ` is `k`-automatic if and only if all of its `k ^ e`-stride
decimations `n ↦ a (k ^ e * n + r)` (`r < k ^ e`) are `k`-automatic. -/
theorem isAutomatic_iff_forall_comp_pow_mul_add {k : ℕ} [NeZero k] (e : ℕ) {a : ℕ → Δ} :
    IsAutomatic k a ↔ ∀ r < k ^ e, IsAutomatic k fun n ↦ a (k ^ e * n + r) := by
  refine ⟨fun ha r _ ↦ ha.comp_mul_add (k ^ e) r, fun h ↦ ?_⟩
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simpa using h 0 one_pos
  · obtain rfl | hk : k = 1 ∨ 2 ≤ k := by
      have := NeZero.ne k
      omega
    · simpa using h 0 (by simp)
    · have hke : 2 ≤ k ^ e := hk.trans (Nat.le_self_pow he.ne' k)
      rw [← isAutomatic_pow_iff hk he, isAutomatic_iff_finite_kernel hke,
        kernel_eq_singleton_union_biUnion]
      refine (Set.finite_singleton a).union ((Set.finite_lt_nat (k ^ e)).biUnion fun r hr ↦ ?_)
      exact ((isAutomatic_pow_iff hk he).mpr (h r hr)).finite_kernel

/-- In every nonzero base `k`, a sequence `a : ℕ → Δ` is `k`-automatic if and only if each of the
`k` decimations `n ↦ a (k * n + r)` (`r < k`) is `k`-automatic. -/
theorem isAutomatic_iff_forall_comp_mul_add {k : ℕ} [NeZero k] {a : ℕ → Δ} :
    IsAutomatic k a ↔ ∀ r < k, IsAutomatic k fun n ↦ a (k * n + r) := by
  simpa using isAutomatic_iff_forall_comp_pow_mul_add (k := k) 1 (a := a)

/-- Upsamples `a : ℕ → Δ` along the residue class `r₀` modulo `M`, placing `a (n / M)` at indices
with `n % M = r₀` and padding with `z` elsewhere. -/
def upsample (M r₀ : ℕ) (z : Δ) (a : ℕ → Δ) (n : ℕ) : Δ :=
  if n % M = r₀ then a (n / M) else z

/-- Definitional unfolding of `upsample`. -/
theorem upsample_def (M r₀ : ℕ) (z : Δ) (a : ℕ → Δ) (n : ℕ) :
    upsample M r₀ z a n = if n % M = r₀ then a (n / M) else z :=
  (rfl)

/-- Upsampling with stride $1$ and residue $0$ leaves any sequence unchanged. -/
@[simp, grind =]
theorem upsample_one_zero (z : Δ) (a : ℕ → Δ) :
    upsample 1 0 z a = a := by
  funext n
  simp [upsample_def, Nat.mod_one]

/-- Upsampling a constant sequence equal to the padding value $z$ returns the constant sequence
$z$. -/
@[simp, grind =]
theorem upsample_const (M r₀ : ℕ) (z : Δ) :
    upsample M r₀ z (fun _ ↦ z) = fun _ ↦ z := by
  funext n
  simp [upsample_def]

/-- When `0 < M ≤ r₀`, no index has residue `r₀` modulo `M`, so `upsample M r₀ z a` is constantly
equal to the padding value `z`. -/
theorem upsample_of_le {M r₀ : ℕ} (hM : 0 < M) (hr : M ≤ r₀) (z : Δ) (a : ℕ → Δ) :
    upsample M r₀ z a = fun _ ↦ z := by
  funext n
  have hmod : n % M < M := Nat.mod_lt n hM
  rw [upsample_def, ite_eq_right (by omega)]

/-- Evaluating `upsample M r₀ z a` along the residue progression `M * n + r` (`r < M`) recovers
`a n` when `r = r₀` and the padding value `z` otherwise. -/
@[grind =]
theorem upsample_mul_add_eq {M r₀ r : ℕ} (hr : r < M) (z : Δ) (a : ℕ → Δ) (n : ℕ) :
    upsample M r₀ z a (M * n + r) = if r = r₀ then a n else z := by
  have hM : 0 < M := by omega
  have hmod : (M * n + r) % M = r := by
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]
  have hdiv : (M * n + r) / M = n := by
    rw [Nat.mul_add_div hM, Nat.div_eq_of_lt hr, add_zero]
  rw [upsample_def, hmod, hdiv]

/-- Along its active residue class $M n + r_0$ ($r_0 < M$), `upsample M r₀ z a` recovers $a(n)$. -/
@[grind =]
theorem upsample_mul_add_self {M r₀ : ℕ} (hr₀ : r₀ < M) (z : Δ) (a : ℕ → Δ) (n : ℕ) :
    upsample M r₀ z a (M * n + r₀) = a n := by
  rw [upsample_mul_add_eq hr₀, ite_eq_left rfl]

/-- Off its active residue class ($r < M$, $r \ne r_0$), `upsample M r₀ z a` evaluates to the
padding value $z$. -/
@[grind =]
theorem upsample_mul_add_of_ne {M r₀ r : ℕ} (hr : r < M) (hne : r ≠ r₀) (z : Δ) (a : ℕ → Δ)
    (n : ℕ) :
    upsample M r₀ z a (M * n + r) = z := by
  rw [upsample_mul_add_eq hr, ite_eq_right hne]

/-- In every nonzero base `k`, for any `e : ℕ`, residue `r₀ < k ^ e`, and padding value `z`, the
radix-power upsampled sequence `upsample (k ^ e) r₀ z a` is `k`-automatic if and only if `a` is
`k`-automatic. -/
theorem isAutomatic_upsample_pow_iff {k e r₀ : ℕ} [NeZero k] (hr₀ : r₀ < k ^ e) (z : Δ)
    {a : ℕ → Δ} :
    IsAutomatic k (upsample (k ^ e) r₀ z a) ↔ IsAutomatic k a := by
  rw [isAutomatic_iff_forall_comp_pow_mul_add (k := k) e]
  constructor
  · intro h
    simpa [upsample_mul_add_self hr₀] using h r₀ hr₀
  · intro ha r hr
    by_cases heq : r = r₀
    · subst heq
      simpa [upsample_mul_add_self hr] using ha
    · simpa [upsample_mul_add_of_ne hr heq] using isAutomatic_const (k := k) z

/-- Radix-power upsampling `upsample (k ^ e) r₀ z a` preserves `k`-automaticity for every
`r₀ : ℕ` (including degenerate residues `r₀ ≥ k ^ e`, where the output is constant). -/
theorem IsAutomatic.upsample_pow {k : ℕ} [NeZero k] {a : ℕ → Δ} (ha : IsAutomatic k a)
    (e r₀ : ℕ) (z : Δ) :
    IsAutomatic k (upsample (k ^ e) r₀ z a) := by
  by_cases hr₀ : r₀ < k ^ e
  · exact (isAutomatic_upsample_pow_iff hr₀ z).mpr ha
  · rw [upsample_of_le (pow_pos (NeZero.pos k) e) (Nat.not_lt.mp hr₀)]
    exact isAutomatic_const z

/-- In every nonzero base `k`, for any residue `r₀ < k` and padding value `z`, `upsample k r₀ z a`
is `k`-automatic if and only if `a` is `k`-automatic. -/
theorem isAutomatic_upsample_iff {k r₀ : ℕ} [NeZero k] (hr₀ : r₀ < k) (z : Δ) {a : ℕ → Δ} :
    IsAutomatic k (upsample k r₀ z a) ↔ IsAutomatic k a := by
  simpa using isAutomatic_upsample_pow_iff (k := k) (e := 1) (by simpa using hr₀) z (a := a)

/-- Single-step radix upsampling `upsample k r₀ z a` preserves `k`-automaticity for every
`r₀ : ℕ`. -/
theorem IsAutomatic.upsample {k : ℕ} [NeZero k] {a : ℕ → Δ} (ha : IsAutomatic k a)
    (r₀ : ℕ) (z : Δ) :
    IsAutomatic k (TauCeti.upsample k r₀ z a) := by
  simpa using ha.upsample_pow 1 r₀ z

end SynthesisAndUpsampling

/-! ### Christol equivalence in characteristic `p`, Cauchy convolutions, and reciprocals -/

section CauchyAndChristol

/-- The Cauchy convolution `(a * b) n = ∑_{i = 0}^n a i * b (n - i)` of two sequences valued in an
additive commutative monoid equipped with multiplication. -/
def cauchyConv {R : Type*} [AddCommMonoid R] [Mul R] (a b : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n + 1), a i * b (n - i)

/-- Definitional unfolding of `cauchyConv`. -/
theorem cauchyConv_def {R : Type*} [AddCommMonoid R] [Mul R] (a b : ℕ → R) (n : ℕ) :
    cauchyConv a b n = ∑ i ∈ Finset.range (n + 1), a i * b (n - i) :=
  (rfl)

/-- The $0$-th term of `cauchyConv a b` is $a(0) \cdot b(0)$. -/
@[simp, grind =]
theorem cauchyConv_zero {R : Type*} [AddCommMonoid R] [Mul R] (a b : ℕ → R) :
    cauchyConv a b 0 = a 0 * b 0 := by
  simp [cauchyConv_def]

/-- Cauchy convolution with the zero sequence on the left vanishes identically. -/
@[simp, grind =]
theorem cauchyConv_zero_left {R : Type*} [NonUnitalNonAssocSemiring R] (b : ℕ → R) :
    cauchyConv 0 b = 0 := by
  funext n
  simp [cauchyConv_def]

/-- Cauchy convolution with the zero sequence on the right vanishes identically. -/
@[simp, grind =]
theorem cauchyConv_zero_right {R : Type*} [NonUnitalNonAssocSemiring R] (a : ℕ → R) :
    cauchyConv a 0 = 0 := by
  funext n
  simp [cauchyConv_def]

/-- Over a commutative multiplication, Cauchy convolution is symmetric. -/
theorem cauchyConv_comm {R : Type*} [AddCommMonoid R] [CommMagma R] (a b : ℕ → R) :
    cauchyConv a b = cauchyConv b a := by
  funext n
  rw [cauchyConv_def, cauchyConv_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have h1 : n + 1 - 1 - i = n - i := by omega
  rw [h1, Nat.sub_sub_self (by omega), mul_comm]

/-- Left distributivity of `cauchyConv` over pointwise addition. -/
theorem cauchyConv_add_left {R : Type*} [NonUnitalNonAssocSemiring R] (a₁ a₂ b : ℕ → R) :
    cauchyConv (a₁ + a₂) b = cauchyConv a₁ b + cauchyConv a₂ b := by
  funext n
  simp [cauchyConv_def, add_mul, Finset.sum_add_distrib]

/-- Right distributivity of `cauchyConv` over pointwise addition. -/
theorem cauchyConv_add_right {R : Type*} [NonUnitalNonAssocSemiring R] (a b₁ b₂ : ℕ → R) :
    cauchyConv a (b₁ + b₂) = cauchyConv a b₁ + cauchyConv a b₂ := by
  funext n
  simp [cauchyConv_def, mul_add, Finset.sum_add_distrib]

/-- The `n`-th coefficient of a product of formal power series `f * g` equals the Cauchy
convolution of their coefficient sequences at `n`. -/
theorem _root_.PowerSeries.coeff_mul_eq_cauchyConv {R : Type*} [Semiring R]
    (f g : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      cauchyConv (fun i ↦ PowerSeries.coeff i f) (fun j ↦ PowerSeries.coeff j g) n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, cauchyConv_def]

/-- The formal power series of `cauchyConv a b` equals the product `PowerSeries.mk a *
PowerSeries.mk b`. -/
@[simp]
theorem _root_.PowerSeries.mk_cauchyConv {R : Type*} [Semiring R] (a b : ℕ → R) :
    PowerSeries.mk (cauchyConv a b) = PowerSeries.mk a * PowerSeries.mk b := by
  ext n
  simp [PowerSeries.coeff_mul_eq_cauchyConv]

/-- Over a finite field `K` of characteristic `p`, a sequence `a : ℕ → Δ` over any alphabet `Δ` is
`p`-automatic if and only if it is `(Fintype.card K)`-automatic. -/
theorem isAutomatic_char_iff_card (K : Type*) [Field K] [Fintype K] (p : ℕ) [NeZero p]
    [CharP K p] {Δ : Type*} {a : ℕ → Δ} :
    IsAutomatic p a ↔ IsAutomatic (Fintype.card K) a := by
  obtain ⟨n, hp, hcard⟩ := FiniteField.card K p
  have : NeZero (p ^ (n : ℕ)) := inferInstance
  exact (isAutomatic_pow_iff hp.two_le n.pos).symm.trans (isAutomatic_congr_base hcard.symm)

/-- **Christol's theorem (cardinality base).** Over a finite field `K`, a formal power series
`f : K⟦X⟧` is algebraic over `K[X]` if and only if its coefficient sequence is
`(Fintype.card K)`-automatic. -/
theorem _root_.PowerSeries.isAlgebraic_iff_isAutomatic_coeff {K : Type*} [Field K] [Fintype K]
    {f : K⟦X⟧} :
    IsAlgebraic K[X] f ↔ IsAutomatic (Fintype.card K) fun n ↦ PowerSeries.coeff n f :=
  ⟨PowerSeries.isAutomatic_coeff_of_isAlgebraic, PowerSeries.isAlgebraic_of_isAutomatic_coeff⟩

/-- **Christol's theorem (prime characteristic base).** Over a finite field `K` of prime
characteristic `p`, a formal power series `f : K⟦X⟧` is algebraic over `K[X]` if and only if its
coefficient sequence is `p`-automatic. -/
theorem _root_.PowerSeries.isAlgebraic_iff_isAutomatic_char_coeff {K : Type*} [Field K]
    [Finite K] (p : ℕ) [NeZero p] [CharP K p] {f : K⟦X⟧} :
    IsAlgebraic K[X] f ↔ IsAutomatic p fun n ↦ PowerSeries.coeff n f := by
  classical
  have := Fintype.ofFinite K
  exact PowerSeries.isAlgebraic_iff_isAutomatic_coeff.trans (isAutomatic_char_iff_card K p).symm

private lemma isAlgebraic_mk_iff_isAutomatic_card {K : Type*} [Field K] [Fintype K]
    {a : ℕ → K} :
    IsAlgebraic K[X] (PowerSeries.mk a) ↔ IsAutomatic (Fintype.card K) a := by
  simpa using PowerSeries.isAlgebraic_iff_isAutomatic_coeff (f := PowerSeries.mk a)

/-- Over a finite field `K`, the Cauchy convolution of two `(Fintype.card K)`-automatic sequences
`a, b : ℕ → K` is `(Fintype.card K)`-automatic. -/
theorem IsAutomatic.cauchyConv_card {K : Type*} [Field K] [Fintype K] {a b : ℕ → K}
    (ha : IsAutomatic (Fintype.card K) a) (hb : IsAutomatic (Fintype.card K) b) :
    IsAutomatic (Fintype.card K) (cauchyConv a b) := by
  rw [← isAlgebraic_mk_iff_isAutomatic_card, PowerSeries.mk_cauchyConv]
  exact (isAlgebraic_mk_iff_isAutomatic_card.mpr ha).mul
    (isAlgebraic_mk_iff_isAutomatic_card.mpr hb)

/-- Over a finite field `K` of characteristic `p`, the Cauchy convolution of two `p`-automatic
sequences `a, b : ℕ → K` is `p`-automatic. -/
theorem IsAutomatic.cauchyConv_char {K : Type*} [Field K] [Finite K] {p : ℕ} [NeZero p]
    [CharP K p] {a b : ℕ → K} (ha : IsAutomatic p a) (hb : IsAutomatic p b) :
    IsAutomatic p (cauchyConv a b) := by
  classical
  have := Fintype.ofFinite K
  exact (isAutomatic_char_iff_card K p).mpr <|
    ((isAutomatic_char_iff_card K p).mp ha).cauchyConv_card
      ((isAutomatic_char_iff_card K p).mp hb)

/-- Over any field `K`, a formal power series `f : K⟦X⟧` with `constantCoeff f ≠ 0` has
multiplicative inverse `f⁻¹` algebraic over `K[X]` if and only if `f` is algebraic over `K[X]`. -/
theorem _root_.PowerSeries.isAlgebraic_inv_iff {K : Type*} [Field K] {f : K⟦X⟧}
    (h0 : PowerSeries.constantCoeff f ≠ 0) :
    IsAlgebraic K[X] f⁻¹ ↔ IsAlgebraic K[X] f := by
  let _ : Invertible f :=
    ⟨f⁻¹, PowerSeries.inv_mul_cancel f h0, PowerSeries.mul_inv_cancel f h0⟩
  exact IsAlgebraic.invOf_iff (R := K[X]) (S := K⟦X⟧) (x := f)

/-- Over a finite field `K`, for any `f : K⟦X⟧` with `constantCoeff f ≠ 0`, the coefficient
sequence of `f⁻¹` is `(Fintype.card K)`-automatic if and only if the coefficient sequence of `f` is
`(Fintype.card K)`-automatic. -/
theorem _root_.PowerSeries.isAutomatic_coeff_inv_iff {K : Type*} [Field K] [Fintype K] {f : K⟦X⟧}
    (h0 : PowerSeries.constantCoeff f ≠ 0) :
    IsAutomatic (Fintype.card K) (fun n ↦ PowerSeries.coeff n f⁻¹) ↔
      IsAutomatic (Fintype.card K) (fun n ↦ PowerSeries.coeff n f) := by
  rw [← PowerSeries.isAlgebraic_iff_isAutomatic_coeff,
    ← PowerSeries.isAlgebraic_iff_isAutomatic_coeff, PowerSeries.isAlgebraic_inv_iff h0]

/-- Over a finite field `K` of characteristic `p`, for any `f : K⟦X⟧` with `constantCoeff f ≠ 0`,
the coefficient sequence of `f⁻¹` is `p`-automatic if and only if the coefficient sequence of `f` is
`p`-automatic. -/
theorem _root_.PowerSeries.isAutomatic_char_coeff_inv_iff {K : Type*} [Field K] [Finite K]
    (p : ℕ) [NeZero p] [CharP K p] {f : K⟦X⟧} (h0 : PowerSeries.constantCoeff f ≠ 0) :
    IsAutomatic p (fun n ↦ PowerSeries.coeff n f⁻¹) ↔
      IsAutomatic p (fun n ↦ PowerSeries.coeff n f) := by
  classical
  have := Fintype.ofFinite K
  rw [isAutomatic_char_iff_card K p, isAutomatic_char_iff_card K p,
    PowerSeries.isAutomatic_coeff_inv_iff h0]

/-- Over a finite field `K`, for any unit `u : K⟦X⟧ˣ`, the coefficient sequence of `(↑u⁻¹ : K⟦X⟧)`
is `(Fintype.card K)`-automatic if and only if the coefficient sequence of `(u : K⟦X⟧)` is
`(Fintype.card K)`-automatic. -/
theorem _root_.PowerSeries.isAutomatic_coeff_units_inv_iff {K : Type*} [Field K] [Fintype K]
    (u : K⟦X⟧ˣ) :
    IsAutomatic (Fintype.card K) (fun n ↦ PowerSeries.coeff n (↑u⁻¹ : K⟦X⟧)) ↔
      IsAutomatic (Fintype.card K) (fun n ↦ PowerSeries.coeff n (u : K⟦X⟧)) := by
  let _ : Invertible (u : K⟦X⟧) := u.invertible
  rw [← PowerSeries.isAlgebraic_iff_isAutomatic_coeff,
    ← PowerSeries.isAlgebraic_iff_isAutomatic_coeff]
  exact IsAlgebraic.invOf_iff (R := K[X]) (S := K⟦X⟧) (x := (u : K⟦X⟧))

/-- Over a finite field `K` of characteristic `p`, for any unit `u : K⟦X⟧ˣ`, the coefficient
sequence of `(↑u⁻¹ : K⟦X⟧)` is `p`-automatic if and only if that of `(u : K⟦X⟧)` is
`p`-automatic. -/
theorem _root_.PowerSeries.isAutomatic_char_coeff_units_inv_iff {K : Type*} [Field K] [Finite K]
    (p : ℕ) [NeZero p] [CharP K p] (u : K⟦X⟧ˣ) :
    IsAutomatic p (fun n ↦ PowerSeries.coeff n (↑u⁻¹ : K⟦X⟧)) ↔
      IsAutomatic p (fun n ↦ PowerSeries.coeff n (u : K⟦X⟧)) := by
  classical
  have := Fintype.ofFinite K
  rw [isAutomatic_char_iff_card K p, isAutomatic_char_iff_card K p,
    PowerSeries.isAutomatic_coeff_units_inv_iff u]

/-- Over a finite field `K`, if `a : ℕ → K` is `(Fintype.card K)`-automatic and `a 0 ≠ 0`, then
`PowerSeries.mk a` is a unit `u : K⟦X⟧ˣ` whose inverse `↑u⁻¹` has `(Fintype.card K)`-automatic
coefficients. -/
theorem IsAutomatic.exists_units_mk_inv_card {K : Type*} [Field K] [Fintype K] {a : ℕ → K}
    (ha : IsAutomatic (Fintype.card K) a) (ha0 : a 0 ≠ 0) :
    ∃ u : K⟦X⟧ˣ, (u : K⟦X⟧) = PowerSeries.mk a ∧
      IsAutomatic (Fintype.card K) fun n ↦ PowerSeries.coeff n (↑u⁻¹ : K⟦X⟧) := by
  have hu : IsUnit (PowerSeries.mk a) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa using ha0.isUnit)
  refine ⟨hu.unit, IsUnit.unit_spec hu, ?_⟩
  rw [PowerSeries.isAutomatic_coeff_units_inv_iff]
  simpa [IsUnit.unit_spec hu] using ha

/-- Over a finite field `K` of characteristic `p`, if `a : ℕ → K` is `p`-automatic and `a 0 ≠ 0`,
then `PowerSeries.mk a` is a unit `u : K⟦X⟧ˣ` whose inverse `↑u⁻¹` has `p`-automatic
coefficients. -/
theorem IsAutomatic.exists_units_mk_inv_char {K : Type*} [Field K] [Finite K] {p : ℕ} [NeZero p]
    [CharP K p] {a : ℕ → K} (ha : IsAutomatic p a) (ha0 : a 0 ≠ 0) :
    ∃ u : K⟦X⟧ˣ, (u : K⟦X⟧) = PowerSeries.mk a ∧
      IsAutomatic p fun n ↦ PowerSeries.coeff n (↑u⁻¹ : K⟦X⟧) := by
  classical
  have := Fintype.ofFinite K
  obtain ⟨u, hu, hinv⟩ := ((isAutomatic_char_iff_card K p).mp ha).exists_units_mk_inv_card ha0
  exact ⟨u, hu, (isAutomatic_char_iff_card K p).mpr hinv⟩

end CauchyAndChristol

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Right-padding the integer parity sequence `n ↦ (n % 2 : ℤ)` by `2` positions with `7` yields a
`2`-automatic sequence over `ℤ`. -/
theorem isAutomatic_shiftRightPad_parityInt :
    IsAutomatic 2 (shiftRightPad 2 (7 : ℤ) fun n : ℕ ↦ ((n % 2 : ℕ) : ℤ)) :=
  (isAutomatic_shiftRightPad_iff 2 (7 : ℤ)).mpr
    (mem_automaticSubring_iff.mp parityIntSeq_mem_automaticSubring)

/-- Right-padding the unbounded sequence `n ↦ (n : ℤ)` does not yield a `2`-automatic sequence. -/
theorem not_isAutomatic_shiftRightPad_natCastInt :
    ¬ IsAutomatic 2 (shiftRightPad 2 (7 : ℤ) fun n : ℕ ↦ (n : ℤ)) := fun h ↦
  natCastIntSeq_notMem_automaticSubring <|
    mem_automaticSubring_iff.mpr ((isAutomatic_shiftRightPad_iff 2 (7 : ℤ)).mp h)

/-- Upsampling the integer parity sequence along residue `3` modulo `4 = 2 ^ 2` yields a
`2`-automatic sequence over `ℤ`. -/
theorem isAutomatic_upsample_parityInt :
    IsAutomatic 2 (upsample 4 3 (0 : ℤ) fun n : ℕ ↦ ((n % 2 : ℕ) : ℤ)) :=
  (isAutomatic_upsample_pow_iff (k := 2) (e := 2) (r₀ := 3) (by decide) (0 : ℤ)).mpr
    (mem_automaticSubring_iff.mp parityIntSeq_mem_automaticSubring)

/-- Upsampling the unbounded sequence `n ↦ (n : ℤ)` along residue `3` modulo `4 = 2 ^ 2` is not
`2`-automatic. -/
theorem not_isAutomatic_upsample_natCastInt :
    ¬ IsAutomatic 2 (upsample 4 3 (0 : ℤ) fun n : ℕ ↦ (n : ℤ)) := fun h ↦
  natCastIntSeq_notMem_automaticSubring <|
    mem_automaticSubring_iff.mpr <|
      (isAutomatic_upsample_pow_iff (k := 2) (e := 2) (r₀ := 3) (by decide) (0 : ℤ)).mp h

/-- Over `ZMod 2`, the Cauchy self-convolution of the constant sequence `1` is `2`-automatic. -/
theorem isAutomatic_cauchyConv_const_one_zmodTwo :
    IsAutomatic 2 (cauchyConv (fun _ : ℕ ↦ (1 : ZMod 2)) (fun _ ↦ 1)) :=
  (isAutomatic_const (k := 2) (1 : ZMod 2)).cauchyConv_char
    (isAutomatic_const (k := 2) (1 : ZMod 2))

/-- Over `ℤ`, although the constant sequence `1` is `2`-automatic, its Cauchy self-convolution
`n ↦ (n + 1 : ℤ)` takes infinitely many values and is therefore not `2`-automatic, showing that
finite-field structure is essential for Cauchy convolution closure. -/
theorem not_isAutomatic_cauchyConv_const_one_int :
    ¬ IsAutomatic 2 (cauchyConv (fun _ : ℕ ↦ (1 : ℤ)) (fun _ ↦ 1)) := by
  intro h
  have heq : cauchyConv (fun _ : ℕ ↦ (1 : ℤ)) (fun _ ↦ 1) = fun n : ℕ ↦ ((n + 1 : ℕ) : ℤ) := by
    funext n
    simp [cauchyConv_def]
  rw [heq] at h
  have hinj : Function.Injective (fun n : ℕ ↦ ((n + 1 : ℕ) : ℤ)) := fun m n hmn ↦ by
    have := Nat.cast_injective (R := ℤ) hmn
    omega
  exact Set.infinite_range_of_injective hinj h.finite_range

/-- Over `ZMod 2`, the formal power series `1 + X` is a unit whose multiplicative inverse in
`(ZMod 2)⟦X⟧ˣ` has `2`-automatic coefficients. -/
theorem exists_units_one_add_X_inv_zmodTwo :
    ∃ u : (ZMod 2)⟦X⟧ˣ, (u : (ZMod 2)⟦X⟧) = 1 + PowerSeries.X ∧
      IsAutomatic 2 fun n ↦ PowerSeries.coeff n (↑u⁻¹ : (ZMod 2)⟦X⟧) := by
  have ha :
      IsAutomatic 2 fun n ↦ PowerSeries.coeff n (1 + PowerSeries.X : (ZMod 2)⟦X⟧) := by
    refine isAutomatic_of_finite_ne (c := (0 : ZMod 2)) ((Set.finite_lt_nat 2).subset ?_)
    intro n hn
    change n < 2
    by_contra hge
    apply hn
    have hn0 : n ≠ 0 := by omega
    have hn1 : n ≠ 1 := by omega
    simp [PowerSeries.coeff_X, hn0, hn1]
  have h0 : PowerSeries.coeff 0 (1 + PowerSeries.X : (ZMod 2)⟦X⟧) ≠ 0 := by simp
  obtain ⟨u, hu, hinv⟩ := ha.exists_units_mk_inv_char h0
  refine ⟨u, ?_, hinv⟩
  rw [hu]
  ext n
  simp

end Witnesses

end TauCeti
