module

public import PaperLib.Combinatorics.IntegerTiling.Basic
public import PaperLib.NumberTheory.Cyclotomic.RamanujanSum
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
import PaperLib.NumberTheory.Sieve.Kloosterman

/-!
# Periodic Integer Tilings: Box Products, Ramanujan Orthogonality, and Sands's Theorem

This module develops the Fourier–cyclotomic box-product calculus for periodic integer tilings in
$\mathbb{Z}/M\mathbb{Z}$: $N$-boxes, the weighted box inner product $\langle u, v \rangle_N$,
multiset and set boxes $\mathbb{W}^N[x]$, $\mathbb{A}^N[x]$, $\mathbb{W}_1^N[w_2]$,
$\mathbb{A}^N[C]$, the DFT of exact-gcd strata via the Ramanujan sum
`PaperLib.Nat.ramanujanSum`, weighted Ramanujan orthogonality, the four-multiset
Fourier–cyclotomic box-product identity, the box-product characterization of cyclic tilings, the
bilinear box-span identity, and Sands's divisor exclusion theorem.

## Main declarations

* `ZMod.boxInner`, `ZMod.boxEntrySum`, `ZMod.multisetBox`, `ZMod.setBox`,
  `ZMod.pairMultisetBox`, `ZMod.pairSetBox`: $N$-box inner product, entry sum, and multiset /
  subset boxes with bilinearity, positive-definiteness, and divisor-set bridges.
* `ZMod.gcdStratum`, `ZMod.sum_gcdStratum_stdAddChar`: exact-gcd strata and their DFT
  realization via `PaperLib.Nat.ramanujanSum`.
* `ZMod.sum_divisors_ramanujanSum_mul_div_totient`: weighted Ramanujan orthogonality over divisors
  of $N$.
* `ZMod.cyclotomicPairSum`, `ZMod.cyclotomicEnergy`, `ZMod.cyclotomicEnergy_eq_zero_iff`,
  `ZMod.boxInner_pairMultisetBox_eq_sum_cyclotomicPairSum`,
  `ZMod.boxInner_pairMultisetBox_self_eq_sum_cyclotomicEnergy`,
  `ZMod.boxInner_pairSetBox_eq_sum_cyclotomicPairSum`,
  `ZMod.boxInner_pairSetBox_self_eq_sum_cyclotomicEnergy`: primitive-root cyclotomic correlations,
  energies, and the four-multiset / symmetric Fourier–cyclotomic box-product identities.
* `ZMod.IsTiling.boxInner_setBox`, `ZMod.IsTiling.boxInner_setBox_self`,
  `ZMod.isTiling_of_card_mul_and_boxInner_eq_one`,
  `ZMod.isTiling_iff_card_mul_and_boxInner_eq_one`: box-product characterization of cyclic tilings.
* `ZMod.setBoxSpan`, `ZMod.IsTiling.boxInner_eq_boxEntrySum_mul_div`: bilinear box-span identity
  on $\mathcal{L}^N(A) \times \mathcal{L}^N(B)$.
* `ZMod.IsTiling.divSet_inter_eq_singleton`, `ZMod.isTiling_iff_card_mul_and_divSet_inter`,
  `ZMod.sands_divSet_inter_zmod_six_witness`, `ZMod.not_isTiling_divSet_inter_zmod_six_witness`:
  Sands's divisor exclusion theorem and concrete `[Nontrivial]` witnesses on
  $\mathbb{Z}/6\mathbb{Z}$.

## References

* Izabella Laba, Itay Londner, *The Coven–Meyerowitz tiling conditions for 3 odd prime factors*,
  arXiv:2106.14044 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial
open scoped ArithmeticFunction.Moebius Real

namespace ZMod

private lemma sum_divisors_div_self {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n ≠ 0)
    (f : ℕ → α) :
    ∑ d ∈ n.divisors, f (n / d) = ∑ d ∈ n.divisors, f d :=
  Finset.sum_bij (fun d _ ↦ n / d)
    (fun _ hd ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn⟩)
    (fun _ hd₁ _ hd₂ h ↦ by
      rw [← Nat.div_div_self (Nat.dvd_of_mem_divisors hd₁) hn,
        ← Nat.div_div_self (Nat.dvd_of_mem_divisors hd₂) hn, h])
    (fun d hd ↦ ⟨n / d,
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn⟩,
      Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn⟩)
    (fun _ _ ↦ rfl)

/-! ### $N$-Boxes, Box Inner Product, and Multiset / Set Boxes -/

section BoxDefinitions

/-- The box inner product $\langle u, v \rangle_N = \sum_{m \mid N} \frac{u_m v_m}{\varphi(N / m)}$
on $N$-boxes $u, v : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def boxInner (N : ℕ) (u v : ℕ → ℝ) : ℝ :=
  ∑ m ∈ N.divisors, u m * v m / (Nat.totient (N / m) : ℝ)

theorem boxInner_def (N : ℕ) (u v : ℕ → ℝ) :
    boxInner N u v = ∑ m ∈ N.divisors, u m * v m / (Nat.totient (N / m) : ℝ) :=
  rfl

/-- Symmetry of the $N$-box inner product `boxInner N`. -/
theorem boxInner_comm (N : ℕ) (u v : ℕ → ℝ) : boxInner N u v = boxInner N v u := by
  simp only [boxInner_def, mul_comm]

@[simp, grind =]
theorem boxInner_zero_left (N : ℕ) (v : ℕ → ℝ) : boxInner N 0 v = 0 := by simp [boxInner_def]

@[simp, grind =]
theorem boxInner_zero_right (N : ℕ) (u : ℕ → ℝ) : boxInner N u 0 = 0 := by simp [boxInner_def]

/-- Left additivity of `boxInner N`. -/
theorem boxInner_add_left (N : ℕ) (u₁ u₂ v : ℕ → ℝ) :
    boxInner N (u₁ + u₂) v = boxInner N u₁ v + boxInner N u₂ v := by
  simp only [boxInner_def, Pi.add_apply, add_mul, add_div, Finset.sum_add_distrib]

/-- Right additivity of `boxInner N`. -/
theorem boxInner_add_right (N : ℕ) (u v₁ v₂ : ℕ → ℝ) :
    boxInner N u (v₁ + v₂) = boxInner N u v₁ + boxInner N u v₂ := by
  rw [boxInner_comm, boxInner_add_left, boxInner_comm N v₁ u, boxInner_comm N v₂ u]

/-- Left homogeneity of `boxInner N`. -/
theorem boxInner_smul_left (N : ℕ) (c : ℝ) (u v : ℕ → ℝ) :
    boxInner N (c • u) v = c * boxInner N u v := by
  simp only [boxInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right homogeneity of `boxInner N`. -/
theorem boxInner_smul_right (N : ℕ) (c : ℝ) (u v : ℕ → ℝ) :
    boxInner N u (c • v) = c * boxInner N u v := by
  rw [boxInner_comm, boxInner_smul_left, boxInner_comm]

/-- Left finite-sum linearity of `boxInner N`. -/
theorem boxInner_sum_left {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) (v : ℕ → ℝ) :
    boxInner N (∑ i ∈ s, f i) v = ∑ i ∈ s, boxInner N (f i) v := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, boxInner_add_left, ih, Finset.sum_insert ha]

/-- Right finite-sum linearity of `boxInner N`. -/
theorem boxInner_sum_right {ι : Type*} (N : ℕ) (s : Finset ι) (u : ℕ → ℝ) (g : ι → ℕ → ℝ) :
    boxInner N u (∑ i ∈ s, g i) = ∑ i ∈ s, boxInner N u (g i) := by
  rw [boxInner_comm, boxInner_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ boxInner_comm N (g i) u

/-- Nonnegativity of `boxInner N u v` when `u` and `v` are nonnegative on `N.divisors`. -/
theorem boxInner_nonneg {N : ℕ} {u v : ℕ → ℝ} (hu : ∀ m ∈ N.divisors, 0 ≤ u m)
    (hv : ∀ m ∈ N.divisors, 0 ≤ v m) : 0 ≤ boxInner N u v :=
  Finset.sum_nonneg fun m hm ↦ div_nonneg (mul_nonneg (hu m hm) (hv m hm)) (Nat.cast_nonneg _)

/-- Nonnegativity of the self inner product `boxInner N u u`. -/
theorem boxInner_self_nonneg (N : ℕ) (u : ℕ → ℝ) : 0 ≤ boxInner N u u :=
  Finset.sum_nonneg fun m _ ↦ div_nonneg (mul_self_nonneg (u m)) (Nat.cast_nonneg _)

/-- Positive-definiteness of `boxInner N` on `N.divisors` for $N \ne 0$:
$\langle u, u \rangle_N = 0$ if and only if $u_m = 0$ for every divisor $m \mid N$. -/
theorem boxInner_self_eq_zero_iff (N : ℕ) [NeZero N] (u : ℕ → ℝ) :
    boxInner N u u = 0 ↔ ∀ m ∈ N.divisors, u m = 0 := by
  rw [boxInner_def, Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
    div_nonneg (mul_self_nonneg (u m)) (Nat.cast_nonneg _)]
  refine forall₂_congr fun m hm ↦ ?_
  have hq : 0 < N / m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.dvd_of_mem_divisors hm))
    (Nat.pos_of_mem_divisors hm)
  have htot : (Nat.totient (N / m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  rw [div_eq_zero_iff, mul_self_eq_zero]
  exact ⟨fun h ↦ h.resolve_right htot, Or.inl⟩

/-- The entry sum $\Sigma(u) = \sum_{m \mid N} u_m$ of an $N$-box
$u : \mathbb{N} \to \mathbb{R}$. -/
def boxEntrySum (N : ℕ) (u : ℕ → ℝ) : ℝ := ∑ m ∈ N.divisors, u m

theorem boxEntrySum_def (N : ℕ) (u : ℕ → ℝ) : boxEntrySum N u = ∑ m ∈ N.divisors, u m := rfl

@[simp, grind =]
theorem boxEntrySum_zero (N : ℕ) : boxEntrySum N 0 = 0 := by simp [boxEntrySum_def]

/-- Additivity of `boxEntrySum N`. -/
theorem boxEntrySum_add (N : ℕ) (u v : ℕ → ℝ) :
    boxEntrySum N (u + v) = boxEntrySum N u + boxEntrySum N v := by
  simp [boxEntrySum_def, Finset.sum_add_distrib]

/-- Scalar homogeneity of `boxEntrySum N`. -/
theorem boxEntrySum_smul (N : ℕ) (c : ℝ) (u : ℕ → ℝ) :
    boxEntrySum N (c • u) = c * boxEntrySum N u := by
  simp [boxEntrySum_def, Finset.mul_sum]

/-- Finite-sum linearity of `boxEntrySum N`. -/
theorem boxEntrySum_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) :
    boxEntrySum N (∑ i ∈ s, f i) = ∑ i ∈ s, boxEntrySum N (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, boxEntrySum_add, ih, Finset.sum_insert ha]

/-- Induced weight at the ambient period $N$ coincides with the original weight `w`. -/
@[grind =]
theorem inducedWeight_self {N : ℕ} [NeZero N] (w : ZMod N → ℤ) (a : ZMod N) :
    inducedWeight N w a = w a := by
  rw [inducedWeight_apply]
  have hfilt : (Finset.univ.filter fun x : ZMod N ↦ (x.val : ZMod N) = a) = {a} := by
    ext x; simp
  rw [hfilt, Finset.sum_singleton]

private lemma gcd_val_castHom_eq {M N : ℕ} [NeZero M] (hN : N ∣ M) (z : ZMod M) :
    Nat.gcd (ZMod.castHom hN (ZMod N) z).val N = Nat.gcd z.val N := by
  rw [← natCast_val_eq_castHom hN, ZMod.val_natCast, ← Nat.gcd_rec N z.val, Nat.gcd_comm]

/-- The $N$-box $\mathbb{W}^N[x]$ of a weighted multiset $w : \mathbb{Z}/M\mathbb{Z} \to \mathbb{Z}$
centered at $x \in \mathbb{Z}/N\mathbb{Z}$:
$\mathbb{W}_m^N[x] = \sum_{a \in \mathbb{Z}/N\mathbb{Z},\, \gcd(\mathrm{val}(x - a), N) = m}
w^N(a)$. -/
def multisetBox {M : ℕ} [NeZero M] (N : ℕ) [NeZero N] (w : ZMod M → ℤ) (x : ZMod N) (m : ℕ) : ℝ :=
  ∑ a : ZMod N with Nat.gcd (x - a).val N = m, (inducedWeight N w a : ℝ)

theorem multisetBox_def {M : ℕ} [NeZero M] (N : ℕ) [NeZero N] (w : ZMod M → ℤ) (x : ZMod N)
    (m : ℕ) :
    multisetBox N w x m =
      ∑ a : ZMod N with Nat.gcd (x - a).val N = m, (inducedWeight N w a : ℝ) :=
  rfl

/-- At the ambient period $N$, `multisetBox N w x m` sums `w a` directly without pushforward. -/
theorem multisetBox_self {N : ℕ} [NeZero N] (w : ZMod N → ℤ) (x : ZMod N) (m : ℕ) :
    multisetBox N w x m = ∑ a : ZMod N with Nat.gcd (x - a).val N = m, (w a : ℝ) := by
  simp only [multisetBox_def, inducedWeight_self]

/-- The entry sum of `multisetBox N w x` equals the total weight $\sum_{a} w(a)$. -/
theorem boxEntrySum_multisetBox {M : ℕ} [NeZero M] (N : ℕ) [NeZero N] (w : ZMod M → ℤ)
    (x : ZMod N) :
    boxEntrySum N (multisetBox N w x) = ∑ a : ZMod M, (w a : ℝ) := by
  rw [boxEntrySum_def]
  simp_rw [multisetBox_def]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, NeZero.ne N⟩),
    ← Int.cast_sum, sum_inducedWeight, Int.cast_sum]

/-- The $N$-box $\mathbb{A}^N[x]$ of a finite subset $A \subseteq \mathbb{Z}/M\mathbb{Z}$ centered
at $x \in \mathbb{Z}/M\mathbb{Z}$, defined by
$\mathbb{A}_m^N[x] = |\{a \in A : \gcd(\mathrm{val}(x - a), N) = m\}|$. -/
def setBox {M : ℕ} (N : ℕ) (A : Finset (ZMod M)) (x : ZMod M) (m : ℕ) : ℝ :=
  ((A.filter fun a ↦ Nat.gcd (x - a).val N = m).card : ℝ)

theorem setBox_def {M : ℕ} (N : ℕ) (A : Finset (ZMod M)) (x : ZMod M) (m : ℕ) :
    setBox N A x m = ((A.filter fun a ↦ Nat.gcd (x - a).val N = m).card : ℝ) :=
  rfl

/-- Every entry of `setBox N A x` is nonnegative. -/
theorem setBox_nonneg {M : ℕ} (N : ℕ) (A : Finset (ZMod M)) (x : ZMod M) (m : ℕ) :
    0 ≤ setBox N A x m :=
  Nat.cast_nonneg _

/-- For $N \mid M$ ($M, N \ne 0$), `setBox N A x m` agrees with `multisetBox N (setWeight A)` at
the residue of $x$ modulo $N$. -/
theorem setBox_eq_multisetBox {M N : ℕ} [NeZero M] [NeZero N] (hN : N ∣ M)
    (A : Finset (ZMod M)) (x : ZMod M) (m : ℕ) :
    setBox N A x m = multisetBox N (setWeight A) (ZMod.castHom hN (ZMod N) x) m := by
  rw [multisetBox_def]
  simp_rw [inducedWeight_eq_sum_castHom hN, Int.cast_sum]
  have hcongr : ∀ y ∈ Finset.univ.filter
        (fun y : ZMod N ↦ Nat.gcd (ZMod.castHom hN (ZMod N) x - y).val N = m),
      (∑ a : ZMod M with ZMod.castHom hN (ZMod N) a = y, (setWeight A a : ℝ)) =
        ∑ a ∈ (Finset.univ.filter fun a : ZMod M ↦ Nat.gcd (x - a).val N = m).filter
          (fun a ↦ ZMod.castHom hN (ZMod N) a = y), (setWeight A a : ℝ) := fun y hy ↦ by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨fun ha ↦ ⟨by rw [← gcd_val_castHom_eq hN, map_sub, ha, hy], ha⟩, And.right⟩
  rw [Finset.sum_congr rfl hcongr, Finset.sum_fiberwise_of_maps_to (fun a ha ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [← map_sub, gcd_val_castHom_eq hN, ha]), setBox_def]
  simp_rw [setWeight_apply, apply_ite (Int.cast (R := ℝ)), Int.cast_one, Int.cast_zero,
    Finset.sum_boole]
  congr 2; ext a; simp [and_comm]

/-- For $N \ne 0$, the entry sum of `setBox N A x` equals $|A|$. -/
theorem boxEntrySum_setBox {M : ℕ} (N : ℕ) [NeZero N] (A : Finset (ZMod M)) (x : ZMod M) :
    boxEntrySum N (setBox N A x) = (A.card : ℝ) := by
  rw [boxEntrySum_def]
  simp_rw [setBox_def, ← Nat.cast_sum]
  congr 1
  have hfib :=
    Finset.sum_card_fiberwise_eq_card_filter A N.divisors (fun a ↦ Nat.gcd (x - a).val N)
  have hfilt : A.filter (fun a ↦ Nat.gcd (x - a).val N ∈ N.divisors) = A :=
    Finset.filter_true_of_mem fun _ _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, NeZero.ne N⟩
  exact hfib.trans (by rw [hfilt])

theorem setBox_pos_iff {M : ℕ} (N : ℕ) (A : Finset (ZMod M)) (x : ZMod M) (m : ℕ) :
    0 < setBox N A x m ↔ ∃ a ∈ A, Nat.gcd (x - a).val N = m := by
  rw [setBox_def, Nat.cast_pos, Finset.card_pos]; simp [Finset.Nonempty]

@[simp, grind =]
theorem setBox_self_eq_ite {M : ℕ} [NeZero M] (A : Finset (ZMod M)) (x : ZMod M) :
    setBox M A x M = if x ∈ A then 1 else 0 := by
  rw [setBox_def]
  have hgcd : ∀ a : ZMod M, Nat.gcd (x - a).val M = M ↔ a = x := fun a ↦ by
    rw [Nat.gcd_eq_right_iff_dvd]
    exact ⟨fun h ↦ (sub_eq_zero.mp ((val_eq_zero _).mp
      (Nat.eq_zero_of_dvd_of_lt h (val_lt _)))).symm, fun h ↦ by subst h; simp⟩
  have hfilt : (A.filter fun a ↦ Nat.gcd (x - a).val M = M) = if x ∈ A then {x} else ∅ := by
    ext a
    by_cases hx : x ∈ A
    · simp only [Finset.mem_filter, hgcd, hx, ↓reduceIte, Finset.mem_singleton]
      exact ⟨And.right, fun hax ↦ ⟨hax.symm ▸ hx, hax⟩⟩
    · simp only [Finset.mem_filter, hgcd, hx, ↓reduceIte, Finset.notMem_empty, iff_false, not_and]
      exact fun ha hax ↦ hx (hax ▸ ha)
  rw [hfilt]; split_ifs <;> simp

/-- The pair-evaluated $N$-box $\mathbb{W}_1^N[w_2]$ of weighted multisets
$w_1, w_2 : \mathbb{Z}/N\mathbb{Z} \to \mathbb{Z}$, defined by
$\mathbb{W}_{1, m}^N[w_2] = \sum_{a, c \in \mathbb{Z}/N\mathbb{Z},\,
\gcd(\mathrm{val}(a - c), N) = m} w_1(a) w_2(c)$. -/
def pairMultisetBox (N : ℕ) [NeZero N] (w₁ w₂ : ZMod N → ℤ) (m : ℕ) : ℝ :=
  ∑ a : ZMod N, ∑ c : ZMod N,
    if Nat.gcd (a - c).val N = m then (w₁ a : ℝ) * (w₂ c : ℝ) else 0

theorem pairMultisetBox_def (N : ℕ) [NeZero N] (w₁ w₂ : ZMod N → ℤ) (m : ℕ) :
    pairMultisetBox N w₁ w₂ m =
      ∑ a : ZMod N, ∑ c : ZMod N,
        if Nat.gcd (a - c).val N = m then (w₁ a : ℝ) * (w₂ c : ℝ) else 0 :=
  rfl

/-- Expansion of `pairMultisetBox N w₁ w₂ m` as a $w_2$-weighted sum of `multisetBox N w₁ c m`. -/
theorem pairMultisetBox_eq_sum_multisetBox {N : ℕ} [NeZero N] (w₁ w₂ : ZMod N → ℤ) (m : ℕ) :
    pairMultisetBox N w₁ w₂ m = ∑ c : ZMod N, (w₂ c : ℝ) * multisetBox N w₁ c m := by
  rw [pairMultisetBox_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [multisetBox_self, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [gcd_val_sub_comm dvd_rfl c a]; split_ifs <;> ring

/-- The pair-evaluated $N$-box $\mathbb{A}^N[C] = \sum_{c \in C} \mathbb{A}^N[c]$ of finite subsets
$A, C \subseteq \mathbb{Z}/M\mathbb{Z}$. -/
def pairSetBox {M : ℕ} (N : ℕ) (A C : Finset (ZMod M)) (m : ℕ) : ℝ :=
  ∑ c ∈ C, setBox N A c m

theorem pairSetBox_def {M : ℕ} (N : ℕ) (A C : Finset (ZMod M)) (m : ℕ) :
    pairSetBox N A C m = ∑ c ∈ C, setBox N A c m :=
  rfl

/-- `pairSetBox N A C` equals the pointwise sum $\sum_{c \in C} \mathbb{A}^N[c]$. -/
theorem pairSetBox_eq_sum_setBox {M : ℕ} (N : ℕ) (A C : Finset (ZMod M)) :
    pairSetBox N A C = ∑ c ∈ C, setBox N A c := by
  ext m; rw [pairSetBox_def, Finset.sum_apply]

@[simp, grind =]
theorem pairSetBox_singleton_right {M : ℕ} (N : ℕ) (A : Finset (ZMod M)) (c : ZMod M) :
    pairSetBox N A {c} = setBox N A c := by
  rw [pairSetBox_eq_sum_setBox, Finset.sum_singleton]

/-- Every entry of `pairSetBox N A C` is nonnegative. -/
theorem pairSetBox_nonneg {M : ℕ} (N : ℕ) (A C : Finset (ZMod M)) (m : ℕ) :
    0 ≤ pairSetBox N A C m :=
  Finset.sum_nonneg fun c _ ↦ setBox_nonneg N A c m

/-- For $N \mid M$ ($M, N \ne 0$), `pairSetBox N A C` equals `pairMultisetBox N` applied to the
induced weights of $A$ and $C$ modulo $N$. -/
theorem pairSetBox_eq_pairMultisetBox {M N : ℕ} [NeZero M] [NeZero N] (hN : N ∣ M)
    (A C : Finset (ZMod M)) (m : ℕ) :
    pairSetBox N A C m =
      pairMultisetBox N (inducedWeight N (setWeight A)) (inducedWeight N (setWeight C)) m := by
  rw [pairSetBox_def, pairMultisetBox_eq_sum_multisetBox]
  have hsumC : ∑ c ∈ C, setBox N A c m =
      ∑ c : ZMod M, (setWeight C c : ℝ) *
        multisetBox N (setWeight A) (ZMod.castHom hN (ZMod N) c) m := by
    simp_rw [setWeight_apply, apply_ite (Int.cast (R := ℝ)), Int.cast_one, Int.cast_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_congr rfl fun c _ ↦ setBox_eq_multisetBox hN A c m
  rw [hsumC, ← Finset.sum_fiberwise Finset.univ (fun c : ZMod M ↦ ZMod.castHom hN (ZMod N) c)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hcongr :
      (∑ c : ZMod M with ZMod.castHom hN (ZMod N) c = y,
          (setWeight C c : ℝ) * multisetBox N (setWeight A) (ZMod.castHom hN (ZMod N) c) m) =
        (∑ c : ZMod M with ZMod.castHom hN (ZMod N) c = y, (setWeight C c : ℝ)) *
          multisetBox N (setWeight A) y m := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]
  rw [hcongr, inducedWeight_eq_sum_castHom hN, Int.cast_sum, multisetBox_self, multisetBox_def]

/-- Positivity of `pairSetBox N A A m` characterizes membership in `divSetAt N A`. -/
theorem pairSetBox_pos_iff_mem_divSetAt {M : ℕ} (N : ℕ) (A : Finset (ZMod M)) (m : ℕ) :
    0 < pairSetBox N A A m ↔ m ∈ divSetAt N A := by
  rw [pairSetBox_def, Finset.sum_pos_iff_of_nonneg (fun c _ ↦ setBox_nonneg N A c m)]
  simp_rw [setBox_pos_iff, mem_divSetAt_iff]

/-- Positivity of `pairSetBox M A A m` characterizes membership in `divSet A`. -/
theorem pairSetBox_self_pos_iff_mem_divSet {M : ℕ} (A : Finset (ZMod M)) (m : ℕ) :
    0 < pairSetBox M A A m ↔ m ∈ divSet A :=
  pairSetBox_pos_iff_mem_divSetAt M A m

@[simp, grind =]
theorem pairSetBox_self_top {M : ℕ} [NeZero M] (A : Finset (ZMod M)) :
    pairSetBox M A A M = (A.card : ℝ) := by
  rw [pairSetBox_def]
  have hsum : ∑ c ∈ A, setBox M A c M = ∑ _c ∈ A, (1 : ℝ) :=
    Finset.sum_congr rfl fun c hc ↦ by simp [hc]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]

end BoxDefinitions

/-! ### DFT of Exact-GCD Strata via Ramanujan Sums -/

section RamanujanDFT

/-- The exact-gcd stratum
$H_m = \{x \in \mathbb{Z}/N\mathbb{Z} : \gcd(\mathrm{val}(x), N) = m\}$. -/
def gcdStratum (N m : ℕ) [NeZero N] : Finset (ZMod N) :=
  Finset.univ.filter fun x : ZMod N ↦ Nat.gcd x.val N = m

theorem gcdStratum_def (N m : ℕ) [NeZero N] :
    gcdStratum N m = Finset.univ.filter fun x : ZMod N ↦ Nat.gcd x.val N = m :=
  rfl

@[simp, grind =]
theorem mem_gcdStratum_iff {N m : ℕ} [NeZero N] {x : ZMod N} :
    x ∈ gcdStratum N m ↔ Nat.gcd x.val N = m := by
  simp [gcdStratum_def]

private lemma sum_filter_dvd_val_stdAddChar {N r : ℕ} [NeZero N] (hr : r ∣ N) (ξ : ZMod N) :
    ∑ x : ZMod N with r ∣ x.val, stdAddChar (x * ξ) =
      if N / r ∣ ξ.val then ((N / r : ℕ) : ℂ) else 0 := by
  set q := N / r
  have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr (NeZero.pos N)
  have hrq : r * q = N := Nat.mul_div_cancel' hr
  have hlt : ∀ k < q, k * r < N := fun k hk ↦ by
    calc k * r < q * r := Nat.mul_lt_mul_of_pos_right hk hr_pos
      _ = N := by rw [mul_comm, hrq]
  have hbij : (∑ x : ZMod N with r ∣ x.val, stdAddChar (x * ξ)) =
      ∑ k ∈ Finset.range q, stdAddChar (((k * r : ℕ) : ZMod N) * ξ) :=
    Finset.sum_bij (fun x _ ↦ x.val / r)
      (fun x _ ↦ Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [hrq]; exact val_lt x)))
      (fun _ hx₁ _ hx₂ h ↦ val_injective N (by
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hx₁).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp hx₂).2, h]))
      (fun k hk ↦ ⟨((k * r : ℕ) : ZMod N),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [val_natCast_of_lt (hlt k (Finset.mem_range.mp hk))]; exact dvd_mul_left r k⟩,
        by rw [val_natCast_of_lt (hlt k (Finset.mem_range.mp hk)), Nat.mul_div_cancel k hr_pos]⟩)
      (fun x hx ↦ by rw [Nat.div_mul_cancel (Finset.mem_filter.mp hx).2, natCast_zmod_val])
  rw [hbij]
  set ω : ℂ := stdAddChar ((r : ZMod N) * ξ)
  have hpow : ∀ k : ℕ, stdAddChar (((k * r : ℕ) : ZMod N) * ξ) = ω ^ k := fun k ↦ by
    rw [show ((k * r : ℕ) : ZMod N) * ξ = k • ((r : ZMod N) * ξ) by simp [Nat.cast_mul, mul_assoc],
      AddChar.map_nsmul_eq_pow]
  simp_rw [hpow]
  have hω_pow : ω ^ q = 1 := by
    rw [← hpow q, mul_comm q r, hrq, natCast_self, zero_mul, AddChar.map_zero_eq_one]
  have hω_one : ω = 1 ↔ q ∣ ξ.val := by
    rw [← (stdAddChar (N := N)).map_zero_eq_one, injective_stdAddChar.eq_iff,
      show (r : ZMod N) * ξ = ((r * ξ.val : ℕ) : ZMod N) by rw [Nat.cast_mul, natCast_zmod_val],
      ZMod.natCast_eq_zero_iff]
    have hdvd_eq : ∀ a : ℕ, (N ∣ r * a ↔ q ∣ a) := fun a ↦ by
      rw [← hrq, mul_dvd_mul_iff_left hr_pos.ne']
    exact hdvd_eq ξ.val
  split_ifs with hq
  · simp [hω_one.mpr hq]
  · have hgeom : (∑ k ∈ Finset.range q, ω ^ k) * (ω - 1) = 0 := by
      rw [geom_sum_mul, hω_pow, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (mt hω_one.mp hq))

private lemma indicator_gcd_val_eq_sum_moebius {N m : ℕ} [NeZero N] (hm : m ∣ N) (x : ZMod N) :
    (if Nat.gcd x.val N = m then (1 : ℤ) else 0) =
      ∑ d ∈ (N / m).divisors, μ d * (if m * d ∣ x.val then 1 else 0) := by
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm (NeZero.pos N)
  by_cases hmx : m ∣ x.val
  · set k := x.val / m
    have hxk : m * k = x.val := Nat.mul_div_cancel' hmx
    have hNm : m * (N / m) = N := Nat.mul_div_cancel' hm
    have hgcd : Nat.gcd x.val N = m ↔ Nat.gcd (N / m) k = 1 := by
      calc Nat.gcd x.val N = m ↔ Nat.gcd (m * k) (m * (N / m)) = m := by rw [hxk, hNm]
        _ ↔ m * Nat.gcd k (N / m) = m * 1 := by rw [Nat.gcd_mul_left, mul_one]
        _ ↔ Nat.gcd (N / m) k = 1 := by rw [Nat.mul_right_inj hm_pos.ne', Nat.gcd_comm]
    simp_rw [hgcd]
    have hdvd_iff : ∀ d : ℕ, m * d ∣ x.val ↔ d ∣ k := fun d ↦ by
      rw [← hxk, mul_dvd_mul_iff_left hm_pos.ne']
    simp_rw [hdvd_iff, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    have hNm_ne : N / m ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hm) hm_pos).ne'
    have hfilt : (N / m).divisors.filter (· ∣ k) = (Nat.gcd (N / m) k).divisors := by
      ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨fun ⟨⟨hdN, _⟩, hdk⟩ ↦ ⟨Nat.dvd_gcd hdN hdk, Nat.gcd_ne_zero_left hNm_ne⟩,
        fun ⟨hdg, _⟩ ↦ ⟨⟨hdg.trans (Nat.gcd_dvd_left _ _), hNm_ne⟩,
          hdg.trans (Nat.gcd_dvd_right _ _)⟩⟩
    rw [hfilt]
    have hmob := congrArg (fun f : ArithmeticFunction ℤ ↦ f (Nat.gcd (N / m) k))
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmob
    exact hmob.symm
  · have hne : Nat.gcd x.val N ≠ m := fun h ↦ hmx (h ▸ Nat.gcd_dvd_left x.val N)
    simp only [hne, ↓reduceIte]
    symm
    exact Finset.sum_eq_zero fun d _ ↦ by
      have hnd : ¬ m * d ∣ x.val := fun h ↦ hmx ((dvd_mul_right m d).trans h)
      simp [hnd]

/-- DFT of the exact-gcd stratum $H_m$: for $N \ne 0$, $m \mid N$, and
$\xi \in \mathbb{Z}/N\mathbb{Z}$,
$\sum_{x \in H_m} e^{2\pi i \mathrm{val}(x)\mathrm{val}(\xi)/N} =
c_{N / m}^{\mathrm{div}}(\mathrm{val}(\xi))$. -/
theorem sum_gcdStratum_stdAddChar {N m : ℕ} [NeZero N] (hm : m ∣ N) (ξ : ZMod N) :
    ∑ x ∈ gcdStratum N m, stdAddChar (x * ξ) = (PaperLib.Nat.ramanujanSum (N / m) ξ.val : ℂ) := by
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm (NeZero.pos N)
  have hq_pos : 0 < N / m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hm) hm_pos
  have hlhs : ∑ x ∈ gcdStratum N m, stdAddChar (x * ξ) =
      ∑ x : ZMod N, ((if Nat.gcd x.val N = m then (1 : ℤ) else 0 : ℤ) : ℂ) *
        stdAddChar (x * ξ) := by
    rw [gcdStratum_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hlhs]
  simp_rw [indicator_gcd_val_eq_sum_moebius hm, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ d ∈ (N / m).divisors,
      (∑ x : ZMod N, (μ d : ℂ) *
          ((if m * d ∣ x.val then (1 : ℤ) else 0 : ℤ) : ℂ) * stdAddChar (x * ξ)) =
        (μ d : ℂ) * (if (N / m) / d ∣ ξ.val then (((N / m) / d : ℕ) : ℂ) else 0) := by
    intro d hd
    have hmd : m * d ∣ N :=
      (mul_dvd_mul_left m (Nat.dvd_of_mem_divisors hd)).trans (Nat.mul_div_cancel' hm).dvd
    have hmul_out :
        (∑ x : ZMod N, (μ d : ℂ) *
            ((if m * d ∣ x.val then (1 : ℤ) else 0 : ℤ) : ℂ) * stdAddChar (x * ξ)) =
          (μ d : ℂ) * ∑ x : ZMod N with m * d ∣ x.val, stdAddChar (x * ξ) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [hmul_out, sum_filter_dvd_val_stdAddChar hmd ξ, Nat.div_div_eq_div_mul]
  rw [Finset.sum_congr rfl hinner]
  have hinv :
      (∑ d ∈ (N / m).divisors,
          (μ d : ℂ) * (if (N / m) / d ∣ ξ.val then (((N / m) / d : ℕ) : ℂ) else 0)) =
        ∑ d' ∈ (N / m).divisors,
          (μ ((N / m) / d') : ℂ) * (if d' ∣ ξ.val then (d' : ℂ) else 0) := by
    rw [← sum_divisors_div_self hq_pos.ne'
      (fun d' ↦ (μ ((N / m) / d') : ℂ) * (if d' ∣ ξ.val then (d' : ℂ) else 0))]
    exact Finset.sum_congr rfl fun d hd ↦ by
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hq_pos.ne']
  rw [hinv, PaperLib.Nat.ramanujanSum_def, Int.cast_sum]
  have hsub : (Nat.gcd (N / m) ξ.val).divisors ⊆ (N / m).divisors :=
    Nat.divisors_subset_of_dvd hq_pos.ne' (Nat.gcd_dvd_left _ _)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun d' hd' ↦ ?_
    have hdξ : d' ∣ ξ.val := (Nat.dvd_of_mem_divisors hd').trans (Nat.gcd_dvd_right _ _)
    simp [hdξ, mul_comm]
  · intro d' hd' hnot
    have hnd : ¬ d' ∣ ξ.val := fun h ↦
      hnot (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (Nat.dvd_of_mem_divisors hd') h,
        Nat.gcd_ne_zero_left hq_pos.ne'⟩)
    simp [hnd]

end RamanujanDFT

/-! ### Weighted Ramanujan Orthogonality -/

section RamanujanOrthogonality

private lemma nat_ramanujanSum_eq_intRamanujanSum (m r : ℕ) :
    PaperLib.Nat.ramanujanSum m r = intRamanujanSum m (r : ℤ) := by
  rw [PaperLib.Nat.ramanujanSum_def, intRamanujanSum_def, Int.gcd_natCast_natCast, Nat.gcd_comm]

private lemma nat_ramanujanSum_mul_of_coprime {x y : ℕ} (hcop : x.Coprime y) (r : ℕ) :
    PaperLib.Nat.ramanujanSum (x * y) r =
      PaperLib.Nat.ramanujanSum x r * PaperLib.Nat.ramanujanSum y r := by
  simp only [nat_ramanujanSum_eq_intRamanujanSum, intRamanujanSum_mul_of_coprime hcop]

private lemma nat_ramanujanSum_prime_pow_of_dvd {p j r : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hdvd : p ^ j ∣ r) :
    PaperLib.Nat.ramanujanSum (p ^ j) r = (Nat.totient (p ^ j) : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [Nat.ramanujanSum_prime_pow_eq hp hj, ite_eq_left hdvd, Nat.add_sub_cancel,
    Nat.totient_prime_pow_succ hp]
  push_cast [Nat.cast_sub hp.one_le]; ring

private noncomputable def ramanujanWeightFn {N : ℕ} (ξ ξ' : ZMod N) :
    ArithmeticFunction ℝ where
  toFun v := (PaperLib.Nat.ramanujanSum v ξ.val : ℝ) * (PaperLib.Nat.ramanujanSum v ξ'.val : ℝ) /
    (Nat.totient v : ℝ)
  map_zero' := by simp

private lemma isMultiplicative_ramanujanWeightFn {N : ℕ} (ξ ξ' : ZMod N) :
    (ramanujanWeightFn ξ ξ').IsMultiplicative := by
  refine ⟨by simp [ramanujanWeightFn], fun {a b} hcop ↦ ?_⟩
  simp only [ramanujanWeightFn, ArithmeticFunction.coe_mk,
    nat_ramanujanSum_mul_of_coprime hcop, Nat.totient_mul hcop, Int.cast_mul, Nat.cast_mul]
  ring

private lemma sum_range_totient_prime_pow {p : ℕ} (hp : p.Prime) (ν : ℕ) :
    ∑ j ∈ Finset.range (ν + 1), ((Nat.totient (p ^ j) : ℕ) : ℝ) = ((p ^ ν : ℕ) : ℝ) := by
  induction ν with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.totient_prime_pow_succ hp]
    push_cast [Nat.cast_sub hp.one_le]; ring

private lemma sum_divisors_ramanujan_prime_pow_le {N p α ν ν' : ℕ} (hp : p.Prime)
    {ξ ξ' : ZMod N} (hν : ν ≤ α) (hν' : ν' ≤ α) (hle : ν ≤ ν')
    (hg : Nat.gcd (p ^ α) ξ.val = p ^ ν) (hg' : Nat.gcd (p ^ α) ξ'.val = p ^ ν') :
    ∑ v ∈ (p ^ α).divisors,
        (PaperLib.Nat.ramanujanSum v ξ.val : ℝ) * (PaperLib.Nat.ramanujanSum v ξ'.val : ℝ) /
          (Nat.totient v : ℝ) =
      if Nat.gcd ξ.val (p ^ α) = Nat.gcd ξ'.val (p ^ α) then
        ((p ^ α : ℕ) : ℝ) / (Nat.totient (p ^ α / Nat.gcd ξ.val (p ^ α)) : ℝ)
      else 0 := by
  have hdvd : ∀ j ≤ α, (p ^ j ∣ ξ.val ↔ j ≤ ν) := fun j hj ↦
    ⟨fun h ↦ (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hg ▸ Nat.dvd_gcd (pow_dvd_pow p hj) h),
      fun h ↦ (pow_dvd_pow p h).trans (hg ▸ Nat.gcd_dvd_right _ _)⟩
  have hdvd' : ∀ j ≤ α, (p ^ j ∣ ξ'.val ↔ j ≤ ν') := fun j hj ↦
    ⟨fun h ↦ (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hg' ▸ Nat.dvd_gcd (pow_dvd_pow p hj) h),
      fun h ↦ (pow_dvd_pow p h).trans (hg' ▸ Nat.gcd_dvd_right _ _)⟩
  have hterm_le : ∀ j ∈ Finset.range (ν + 1),
      (PaperLib.Nat.ramanujanSum (p ^ j) ξ.val : ℝ) *
          (PaperLib.Nat.ramanujanSum (p ^ j) ξ'.val : ℝ) /
          (Nat.totient (p ^ j) : ℝ) =
        ((Nat.totient (p ^ j) : ℕ) : ℝ) := fun j hj ↦ by
    rw [Finset.mem_range] at hj
    rcases eq_or_ne j 0 with rfl | hj0; · simp
    have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
    rw [nat_ramanujanSum_prime_pow_of_dvd hp hj1 ((hdvd j (by omega)).mpr (by omega)),
      nat_ramanujanSum_prime_pow_of_dvd hp hj1 ((hdvd' j (by omega)).mpr (by omega))]
    push_cast
    exact mul_div_cancel_right₀ _
      (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (pow_pos hp.pos j)).ne')
  rw [Nat.sum_divisors_prime_pow hp, Nat.gcd_comm ξ.val _, Nat.gcd_comm ξ'.val _, hg, hg']
  rcases eq_or_lt_of_le hν with rfl | hν_lt
  · obtain rfl : ν' = ν := le_antisymm hν' hle
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Nat.div_self (pow_pos hp.pos _),
      Nat.totient_one, Nat.cast_one, div_one, Finset.sum_congr rfl hterm_le,
      sum_range_totient_prime_pow hp]
  · have hrange : Finset.range (α + 1) = Finset.range (ν + 2) ∪ Finset.Ico (ν + 2) (α + 1) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (ν + 2)) (Finset.Ico (ν + 2) (α + 1)) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        rw [Finset.mem_range] at hj1; rw [Finset.mem_Ico] at hj2; omega
    have htail : ∑ j ∈ Finset.Ico (ν + 2) (α + 1),
        (PaperLib.Nat.ramanujanSum (p ^ j) ξ.val : ℝ) *
            (PaperLib.Nat.ramanujanSum (p ^ j) ξ'.val : ℝ) /
            (Nat.totient (p ^ j) : ℝ) =
        0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      have hnot : ¬ p ^ (j - 1) ∣ ξ.val := by rw [hdvd (j - 1) (by omega)]; omega
      have hnot' : ¬ p ^ j ∣ ξ.val := fun h ↦ hnot ((pow_dvd_pow p (Nat.sub_le j 1)).trans h)
      rw [Nat.ramanujanSum_prime_pow_eq hp (by omega), ite_eq_right hnot', ite_eq_right hnot]; simp
    rw [hrange, Finset.sum_union hdisj, htail, add_zero, Finset.sum_range_succ,
      Finset.sum_congr rfl hterm_le, sum_range_totient_prime_pow hp]
    have hξ_next : PaperLib.Nat.ramanujanSum (p ^ (ν + 1)) ξ.val = -((p ^ ν : ℕ) : ℤ) := by
      rw [Nat.ramanujanSum_prime_pow_eq hp (Nat.succ_pos ν), Nat.succ_sub_one,
        ite_eq_right (by rw [hdvd (ν + 1) (by omega)]; omega),
        ite_eq_left ((hdvd ν hν_lt.le).mpr le_rfl), Nat.cast_pow]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have hξ'_next : PaperLib.Nat.ramanujanSum (p ^ (ν + 1)) ξ'.val = -((p ^ ν : ℕ) : ℤ) := by
        rw [Nat.ramanujanSum_prime_pow_eq hp (Nat.succ_pos ν), Nat.succ_sub_one,
          ite_eq_right (by rw [hdvd' (ν + 1) (by omega)]; omega),
          ite_eq_left ((hdvd' ν hν_lt.le).mpr le_rfl), Nat.cast_pow]
      simp only [↓reduceIte, Nat.pow_div hν_lt.le hp.pos,
        Nat.totient_prime_pow hp (by omega : 0 < α - ν), hξ_next, hξ'_next,
        Nat.totient_prime_pow_succ hp]
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      have hp_sub : (p : ℝ) - 1 ≠ 0 := by linarith
      have hp_ne : (p : ℝ) ≠ 0 := by linarith
      have hpow_rel : (p : ℝ) ^ α = (p : ℝ) ^ (ν + 1) * (p : ℝ) ^ (α - ν - 1) := by
        rw [← pow_add]; congr 1; omega
      push_cast [Nat.cast_sub hp.one_le]
      rw [hpow_rel]; field_simp [hp_sub, hp_ne]; ring
    · have hne : p ^ ν ≠ p ^ ν' := fun h ↦ hlt.ne (Nat.pow_right_injective hp.one_lt h)
      have hξ'_next :
          PaperLib.Nat.ramanujanSum (p ^ (ν + 1)) ξ'.val = (Nat.totient (p ^ (ν + 1)) : ℤ) :=
        nat_ramanujanSum_prime_pow_of_dvd hp (Nat.succ_pos ν)
          ((hdvd' (ν + 1) (by omega)).mpr (by omega))
      have htot_ne : (Nat.totient (p ^ (ν + 1)) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (pow_pos hp.pos (ν + 1))).ne'
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hξ_next, hξ'_next]
      push_cast; rw [mul_div_cancel_right₀ _ htot_ne]; ring

private lemma sum_divisors_ramanujan_aux {N : ℕ} (ξ ξ' : ZMod N) {n : ℕ} (hn : n ≠ 0) :
    ∑ v ∈ n.divisors,
        (PaperLib.Nat.ramanujanSum v ξ.val : ℝ) * (PaperLib.Nat.ramanujanSum v ξ'.val : ℝ) /
          (Nat.totient v : ℝ) =
      if Nat.gcd ξ.val n = Nat.gcd ξ'.val n then
        (n : ℝ) / (Nat.totient (n / Nat.gcd ξ.val n) : ℝ)
      else 0 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hn
  | one => simp
  | prime_pow p α hp hα =>
    obtain ⟨ν, hν, hg⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ α) ξ.val)
    obtain ⟨ν', hν', hg'⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ α) ξ'.val)
    rcases le_total ν ν' with hle | hle
    · exact sum_divisors_ramanujan_prime_pow_le hp hν hν' hle hg hg'
    · have hsym := sum_divisors_ramanujan_prime_pow_le hp hν' hν hle hg' hg
      have hlhs :
          (∑ v ∈ (p ^ α).divisors,
              (PaperLib.Nat.ramanujanSum v ξ.val : ℝ) * (PaperLib.Nat.ramanujanSum v ξ'.val : ℝ) /
                (Nat.totient v : ℝ)) =
            ∑ v ∈ (p ^ α).divisors,
              (PaperLib.Nat.ramanujanSum v ξ'.val : ℝ) * (PaperLib.Nat.ramanujanSum v ξ.val : ℝ) /
                (Nat.totient v : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hlhs, hsym]
      by_cases h : Nat.gcd ξ.val (p ^ α) = Nat.gcd ξ'.val (p ^ α)
      · simp [h]
      · simp [h, Ne.symm h]
  | coprime a b ha hb hcop iha ihb =>
    have hmul_lhs :
        (∑ v ∈ (a * b).divisors,
            (PaperLib.Nat.ramanujanSum v ξ.val : ℝ) * (PaperLib.Nat.ramanujanSum v ξ'.val : ℝ) /
              (Nat.totient v : ℝ)) =
          (∑ v ∈ a.divisors,
              (PaperLib.Nat.ramanujanSum v ξ.val : ℝ) * (PaperLib.Nat.ramanujanSum v ξ'.val : ℝ) /
                (Nat.totient v : ℝ)) *
            (∑ v ∈ b.divisors,
              (PaperLib.Nat.ramanujanSum v ξ.val : ℝ) * (PaperLib.Nat.ramanujanSum v ξ'.val : ℝ) /
                (Nat.totient v : ℝ)) := by
      have hzeta : ∀ m : ℕ,
          (∑ v ∈ m.divisors,
              (PaperLib.Nat.ramanujanSum v ξ.val : ℝ) * (PaperLib.Nat.ramanujanSum v ξ'.val : ℝ) /
                (Nat.totient v : ℝ)) =
            (ramanujanWeightFn ξ ξ' * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m :=
        fun m ↦ (ArithmeticFunction.coe_mul_zeta_apply (f := ramanujanWeightFn ξ ξ')).symm
      rw [hzeta (a * b), hzeta a, hzeta b]
      exact ((isMultiplicative_ramanujanWeightFn ξ ξ').mul
        ArithmeticFunction.isMultiplicative_zeta.natCast).map_mul_of_coprime hcop
    rw [hmul_lhs, iha (by omega), ihb (by omega)]
    have hg1 : Nat.gcd ξ.val (a * b) = Nat.gcd ξ.val a * Nat.gcd ξ.val b := hcop.gcd_mul ξ.val
    have hg2 : Nat.gcd ξ'.val (a * b) = Nat.gcd ξ'.val a * Nat.gcd ξ'.val b := hcop.gcd_mul ξ'.val
    have heq_iff : Nat.gcd ξ.val (a * b) = Nat.gcd ξ'.val (a * b) ↔
        Nat.gcd ξ.val a = Nat.gcd ξ'.val a ∧ Nat.gcd ξ.val b = Nat.gcd ξ'.val b := by
      rw [hg1, hg2]
      refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
      · calc Nat.gcd ξ.val a = Nat.gcd (Nat.gcd ξ.val a * Nat.gcd ξ.val b) a := by
              rw [(hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)).gcd_mul_right_cancel,
                Nat.gcd_eq_left (Nat.gcd_dvd_right _ _)]
          _ = Nat.gcd (Nat.gcd ξ'.val a * Nat.gcd ξ'.val b) a := by rw [h]
          _ = Nat.gcd ξ'.val a := by
              rw [(hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)).gcd_mul_right_cancel,
                Nat.gcd_eq_left (Nat.gcd_dvd_right _ _)]
      · calc Nat.gcd ξ.val b = Nat.gcd (Nat.gcd ξ.val a * Nat.gcd ξ.val b) b := by
              rw [(hcop.coprime_dvd_left (Nat.gcd_dvd_right _ _)).gcd_mul_left_cancel,
                Nat.gcd_eq_left (Nat.gcd_dvd_right _ _)]
          _ = Nat.gcd (Nat.gcd ξ'.val a * Nat.gcd ξ'.val b) b := by rw [h]
          _ = Nat.gcd ξ'.val b := by
              rw [(hcop.coprime_dvd_left (Nat.gcd_dvd_right _ _)).gcd_mul_left_cancel,
                Nat.gcd_eq_left (Nat.gcd_dvd_right _ _)]
    by_cases ha_eq : Nat.gcd ξ.val a = Nat.gcd ξ'.val a <;>
      by_cases hb_eq : Nat.gcd ξ.val b = Nat.gcd ξ'.val b
    · have hab : Nat.gcd ξ.val (a * b) = Nat.gcd ξ'.val (a * b) := heq_iff.mpr ⟨ha_eq, hb_eq⟩
      have hdiv_ab : a * b / Nat.gcd ξ.val (a * b) =
          (a / Nat.gcd ξ.val a) * (b / Nat.gcd ξ.val b) := by
        rw [hg1, Nat.mul_div_mul_comm (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)]
      have hcop_div : (a / Nat.gcd ξ.val a).Coprime (b / Nat.gcd ξ.val b) :=
        (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))).coprime_dvd_right
          (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha_eq h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hb_eq h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hab h), hdiv_ab, Nat.totient_mul hcop_div,
        Nat.cast_mul, Nat.cast_mul]
      ring
    · have hnab : ¬ Nat.gcd ξ.val (a * b) = Nat.gcd ξ'.val (a * b) := fun h ↦ hb_eq (heq_iff.mp h).2
      simp [ha_eq, hb_eq, hnab]
    · have hnab : ¬ Nat.gcd ξ.val (a * b) = Nat.gcd ξ'.val (a * b) := fun h ↦ ha_eq (heq_iff.mp h).1
      simp [ha_eq, hb_eq, hnab]
    · have hnab : ¬ Nat.gcd ξ.val (a * b) = Nat.gcd ξ'.val (a * b) := fun h ↦ ha_eq (heq_iff.mp h).1
      simp [ha_eq, hb_eq, hnab]

/-- Weighted Ramanujan orthogonality: for $N \ne 0$ and $\xi, \xi' \in \mathbb{Z}/N\mathbb{Z}$,
$\sum_{v \mid N} \frac{c_v^{\mathrm{div}}(\mathrm{val}(\xi))\,
c_v^{\mathrm{div}}(\mathrm{val}(\xi'))}{\varphi(v)}$ equals
$\frac{N}{\varphi(N / \gcd(\mathrm{val}(\xi), N))}$ if
$\gcd(\mathrm{val}(\xi), N) = \gcd(\mathrm{val}(\xi'), N)$ and $0$ otherwise. -/
theorem sum_divisors_ramanujanSum_mul_div_totient {N : ℕ} [NeZero N] (ξ ξ' : ZMod N) :
    ∑ v ∈ N.divisors,
        (PaperLib.Nat.ramanujanSum v ξ.val : ℝ) * (PaperLib.Nat.ramanujanSum v ξ'.val : ℝ) /
          (Nat.totient v : ℝ) =
      if Nat.gcd ξ.val N = Nat.gcd ξ'.val N then
        (N : ℝ) / (Nat.totient (N / Nat.gcd ξ.val N) : ℝ)
      else 0 :=
  sum_divisors_ramanujan_aux ξ ξ' (NeZero.ne N)

end RamanujanOrthogonality

/-! ### Four-Multiset Fourier–Cyclotomic Box-Product Identity -/

section FourierCyclotomicIdentity

/-- The primitive-$d$-th-root cyclotomic correlation
$\sum_{\zeta \in \mu_d^*} P(\zeta)\,\overline{Q(\zeta)} \in \mathbb{C}$
for polynomials $P, Q \in \mathbb{Z}[X]$. -/
noncomputable def cyclotomicPairSum (d : ℕ) (P Q : Polynomial ℤ) : ℂ :=
  ∑ ζ ∈ primitiveRoots d ℂ, Polynomial.aeval ζ P * star (Polynomial.aeval ζ Q)

theorem cyclotomicPairSum_def (d : ℕ) (P Q : Polynomial ℤ) :
    cyclotomicPairSum d P Q =
      ∑ ζ ∈ primitiveRoots d ℂ, Polynomial.aeval ζ P * star (Polynomial.aeval ζ Q) :=
  rfl

/-- The primitive-$d$-th-root cyclotomic energy
$\mathcal{E}_d(P) = \sum_{\zeta \in \mu_d^*} |P(\zeta)|^2 \in \mathbb{R}$
for a polynomial $P \in \mathbb{Z}[X]$. -/
noncomputable def cyclotomicEnergy (d : ℕ) (P : Polynomial ℤ) : ℝ :=
  ∑ ζ ∈ primitiveRoots d ℂ, ‖Polynomial.aeval (R := ℤ) ζ P‖ ^ 2

theorem cyclotomicEnergy_def (d : ℕ) (P : Polynomial ℤ) :
    cyclotomicEnergy d P = ∑ ζ ∈ primitiveRoots d ℂ, ‖Polynomial.aeval (R := ℤ) ζ P‖ ^ 2 :=
  rfl

private lemma aeval_one_int (P : Polynomial ℤ) :
    Polynomial.aeval (1 : ℂ) P = ((P.eval (1 : ℤ) : ℤ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

@[simp, grind =]
theorem cyclotomicPairSum_one (P Q : Polynomial ℤ) :
    cyclotomicPairSum 1 P Q = ((P.eval (1 : ℤ) : ℤ) : ℂ) * ((Q.eval (1 : ℤ) : ℤ) : ℂ) := by
  rw [cyclotomicPairSum_def, IsPrimitiveRoot.primitiveRoots_one, Finset.sum_singleton,
    aeval_one_int, aeval_one_int, star_intCast]

@[simp, grind =]
theorem cyclotomicEnergy_one (P : Polynomial ℤ) :
    cyclotomicEnergy 1 P = ((P.eval (1 : ℤ) : ℤ) : ℝ) ^ 2 := by
  rw [cyclotomicEnergy_def, IsPrimitiveRoot.primitiveRoots_one, Finset.sum_singleton,
    aeval_one_int, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Diagonal evaluation of `cyclotomicPairSum` recovers the real `cyclotomicEnergy`. -/
theorem cyclotomicPairSum_self (d : ℕ) (P : Polynomial ℤ) :
    cyclotomicPairSum d P P = (cyclotomicEnergy d P : ℂ) := by
  rw [cyclotomicPairSum_def, cyclotomicEnergy_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

/-- The cyclotomic energy $\mathcal{E}_d(P)$ is nonnegative. -/
theorem cyclotomicEnergy_nonneg (d : ℕ) (P : Polynomial ℤ) : 0 ≤ cyclotomicEnergy d P :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma aeval_eq_zero_iff_cyclotomic_dvd_of_isPrimitiveRoot {d : ℕ} (hd : 0 < d) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ d) (P : Polynomial ℤ) :
    Polynomial.aeval ζ P = 0 ↔ Polynomial.cyclotomic d ℤ ∣ P := by
  rw [Polynomial.cyclotomic_eq_minpoly hζ hd]
  exact ⟨fun h ↦ minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hd) h,
    fun ⟨Q, hQ⟩ ↦ by rw [hQ, map_mul, minpoly.aeval, zero_mul]⟩

/-- For $d > 0$ and $P \in \mathbb{Z}[X]$, the cyclotomic energy $\mathcal{E}_d(P)$ vanishes if and
only if $\Phi_d(X) \mid P(X)$ in $\mathbb{Z}[X]$. -/
theorem cyclotomicEnergy_eq_zero_iff {d : ℕ} (hd : 0 < d) (P : Polynomial ℤ) :
    cyclotomicEnergy d P = 0 ↔ Polynomial.cyclotomic d ℤ ∣ P := by
  rw [cyclotomicEnergy_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ ?_, fun h ζ hζ ↦ ?_⟩
  · have hprim := Complex.isPrimitiveRoot_exp d hd.ne'
    have hzero : Polynomial.aeval (Complex.exp (2 * π * Complex.I / d)) P = 0 := by
      have hsq := h _ ((mem_primitiveRoots hd).mpr hprim)
      rwa [sq_eq_zero_iff, norm_eq_zero] at hsq
    exact (aeval_eq_zero_iff_cyclotomic_dvd_of_isPrimitiveRoot hd hprim P).mp hzero
  · rw [(aeval_eq_zero_iff_cyclotomic_dvd_of_isPrimitiveRoot hd ((mem_primitiveRoots hd).mp hζ)
      P).mpr h, norm_zero, zero_pow two_ne_zero]

/-- If $\Phi_d(X) \mid P(X)$ ($d > 0$), then `cyclotomicPairSum d P Q = 0`. -/
theorem cyclotomicPairSum_eq_zero_of_cyclotomic_dvd_left {d : ℕ} (hd : 0 < d) {P : Polynomial ℤ}
    (hP : Polynomial.cyclotomic d ℤ ∣ P) (Q : Polynomial ℤ) :
    cyclotomicPairSum d P Q = 0 :=
  Finset.sum_eq_zero fun _ hζ ↦ by
    rw [(aeval_eq_zero_iff_cyclotomic_dvd_of_isPrimitiveRoot hd ((mem_primitiveRoots hd).mp hζ)
      P).mpr hP, zero_mul]

/-- If $\Phi_d(X) \mid Q(X)$ ($d > 0$), then `cyclotomicPairSum d P Q = 0`. -/
theorem cyclotomicPairSum_eq_zero_of_cyclotomic_dvd_right {d : ℕ} (hd : 0 < d) (P : Polynomial ℤ)
    {Q : Polynomial ℤ} (hQ : Polynomial.cyclotomic d ℤ ∣ Q) :
    cyclotomicPairSum d P Q = 0 :=
  Finset.sum_eq_zero fun _ hζ ↦ by
    rw [(aeval_eq_zero_iff_cyclotomic_dvd_of_isPrimitiveRoot hd ((mem_primitiveRoots hd).mp hζ)
      Q).mpr hQ, star_zero, mul_zero]

/-- Evaluating the induced mask polynomial modulo $N \mid M$ at any $N$-th root of unity $\zeta$
agrees with evaluating `maskPoly w` at $\zeta$. -/
theorem aeval_maskPoly_inducedWeight_eq {M N : ℕ} [NeZero M] [NeZero N] (hN : N ∣ M)
    (w : ZMod M → ℤ) {ζ : ℂ} (hζ : ζ ^ N = 1) :
    Polynomial.aeval ζ (maskPoly (inducedWeight N w)) = Polynomial.aeval ζ (maskPoly w) := by
  obtain ⟨Q, hQ⟩ := X_pow_sub_one_dvd_maskPoly_sub_inducedWeight hN w
  have heval := congrArg (Polynomial.aeval ζ) hQ
  simp only [map_sub, map_mul, map_pow, Polynomial.aeval_X, map_one, hζ, sub_self,
    zero_mul] at heval
  exact (sub_eq_zero.mp heval).symm

/-- For $d \mid N \mid M$, pushing weights forward to $\mathbb{Z}/N\mathbb{Z}$ preserves
`cyclotomicPairSum d`. -/
theorem cyclotomicPairSum_maskPoly_inducedWeight {M N d : ℕ} [NeZero M] [NeZero N] (hN : N ∣ M)
    (hd : d ∣ N) (w₁ w₂ : ZMod M → ℤ) :
    cyclotomicPairSum d (maskPoly (inducedWeight N w₁)) (maskPoly (inducedWeight N w₂)) =
      cyclotomicPairSum d (maskPoly w₁) (maskPoly w₂) :=
  Finset.sum_congr rfl fun ζ hζ ↦ by
    obtain ⟨k, hk⟩ := hd
    have hζN : ζ ^ N = 1 := by
      rw [hk, pow_mul, (isPrimitiveRoot_of_mem_primitiveRoots hζ).pow_eq_one, one_pow]
    rw [aeval_maskPoly_inducedWeight_eq hN w₁ hζN, aeval_maskPoly_inducedWeight_eq hN w₂ hζN]

/-- For $d \mid N \mid M$, pushing a weight forward to $\mathbb{Z}/N\mathbb{Z}$ preserves
`cyclotomicEnergy d`. -/
theorem cyclotomicEnergy_maskPoly_inducedWeight {M N d : ℕ} [NeZero M] [NeZero N] (hN : N ∣ M)
    (hd : d ∣ N) (w : ZMod M → ℤ) :
    cyclotomicEnergy d (maskPoly (inducedWeight N w)) = cyclotomicEnergy d (maskPoly w) :=
  Finset.sum_congr rfl fun ζ hζ ↦ by
    obtain ⟨k, hk⟩ := hd
    have hζN : ζ ^ N = 1 := by
      rw [hk, pow_mul, (isPrimitiveRoot_of_mem_primitiveRoots hζ).pow_eq_one, one_pow]
    rw [aeval_maskPoly_inducedWeight_eq hN w hζN]

private lemma star_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    star (stdAddChar x) = stdAddChar (-x) := by
  change star ((toCircle x : Circle) : ℂ) = ((toCircle (-x) : Circle) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.star_def]

private lemma aeval_stdAddChar_maskPoly {N : ℕ} [NeZero N] (w : ZMod N → ℤ) (ξ : ZMod N) :
    Polynomial.aeval (stdAddChar ξ) (maskPoly w) =
      ∑ a : ZMod N, (w a : ℂ) * stdAddChar (a * ξ) := by
  rw [maskPoly_def, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Polynomial.aeval_monomial, eq_intCast, ← AddChar.map_nsmul_eq_pow]; simp

private lemma sum_stdAddChar_mul_eq_ite {N : ℕ} [NeZero N] (t : ZMod N) :
    ∑ ξ : ZMod N, stdAddChar (t * ξ) = if t = 0 then (N : ℂ) else 0 := by
  split_ifs with ht
  · simp [ht]
  · exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N ht)

private lemma pairMultisetBox_cast_eq_sum_dft {N : ℕ} [NeZero N] (wA wC : ZMod N → ℤ) {m : ℕ}
    (hm : m ∣ N) :
    (pairMultisetBox N wA wC m : ℂ) =
      (N : ℂ)⁻¹ * ∑ ξ : ZMod N,
        Polynomial.aeval (stdAddChar ξ) (maskPoly wA) *
          star (Polynomial.aeval (stdAddChar ξ) (maskPoly wC)) *
          (PaperLib.Nat.ramanujanSum (N / m) ξ.val : ℂ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hind : ∀ a c : ZMod N,
      (if Nat.gcd (a - c).val N = m then (1 : ℂ) else 0) =
        (N : ℂ)⁻¹ * ∑ ξ : ZMod N,
          stdAddChar (a * ξ) * star (stdAddChar (c * ξ)) *
            (PaperLib.Nat.ramanujanSum (N / m) ξ.val : ℂ) := by
    intro a c
    have hstep1 : (if Nat.gcd (a - c).val N = m then (1 : ℂ) else 0) =
        ∑ z ∈ gcdStratum N m, if a - c - z = 0 then (1 : ℂ) else 0 := by
      simp_rw [show ∀ z : ZMod N, (a - c - z = 0 ↔ z = a - c) from fun _ ↦ by
        rw [sub_eq_zero, eq_comm], Finset.sum_ite_eq', mem_gcdStratum_iff]
    rw [hstep1]
    have hstep2 : ∀ z : ZMod N, (if a - c - z = 0 then (1 : ℂ) else 0) =
        (N : ℂ)⁻¹ * ∑ ξ : ZMod N, stdAddChar ((a - c - z) * ξ) := fun z ↦ by
      rw [sum_stdAddChar_mul_eq_ite]; split_ifs <;> simp [hN0]
    simp_rw [hstep2, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    have hsplit : ∀ z : ZMod N, stdAddChar ((a - c - z) * ξ) =
        stdAddChar (a * ξ) * star (stdAddChar (c * ξ)) * star (stdAddChar (z * ξ)) := fun z ↦ by
      rw [star_stdAddChar, star_stdAddChar, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1; ring
    simp_rw [hsplit, ← Finset.mul_sum, ← star_sum, sum_gcdStratum_stdAddChar hm ξ, star_intCast]
  rw [pairMultisetBox_def, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_sum]
  have hrew : (∑ a : ZMod N, ∑ c : ZMod N,
        ((if Nat.gcd (a - c).val N = m then (wA a : ℝ) * (wC c : ℝ) else 0 : ℝ) : ℂ)) =
      ∑ a : ZMod N, ∑ c : ZMod N,
        (wA a : ℂ) * (wC c : ℂ) * (if Nat.gcd (a - c).val N = m then (1 : ℂ) else 0) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hrew]
  have hterm : ∀ a c : ZMod N,
      (wA a : ℂ) * (wC c : ℂ) * (if Nat.gcd (a - c).val N = m then (1 : ℂ) else 0) =
        ∑ ξ : ZMod N, (N : ℂ)⁻¹ * ((wA a : ℂ) * stdAddChar (a * ξ) *
          ((wC c : ℂ) * star (stdAddChar (c * ξ))) *
          (PaperLib.Nat.ramanujanSum (N / m) ξ.val : ℂ)) := fun a c ↦ by
    rw [hind a c, ← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [aeval_stdAddChar_maskPoly wA ξ, aeval_stdAddChar_maskPoly wC ξ, star_sum,
    Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [star_mul', star_intCast]

private lemma sum_gcdStratum_eq_sum_primitiveRoots {N d : ℕ} [NeZero N] (hd : d ∈ N.divisors)
    (f : ℂ → ℂ) :
    ∑ ξ ∈ gcdStratum N (N / d), f (stdAddChar ξ) = ∑ ζ ∈ primitiveRoots d ℂ, f ζ := by
  have hd_dvd : d ∣ N := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  set r := N / d
  have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hd_dvd) hd_pos
  have hrd : r * d = N := Nat.div_mul_cancel hd_dvd
  have hcast_exp : ∀ k : ℕ,
      stdAddChar (((r * k : ℕ) : ZMod N)) = Complex.exp (2 * π * Complex.I * (k / d)) := fun k ↦ by
    rw [← Int.cast_natCast (r * k), stdAddChar_coe, Int.cast_natCast, Nat.cast_mul]
    congr 1
    have hN_eq : (N : ℂ) = (r : ℂ) * (d : ℂ) := by exact_mod_cast hrd.symm
    rw [hN_eq]
    field_simp [Nat.cast_ne_zero.mpr hr_pos.ne', Nat.cast_ne_zero.mpr hd_pos.ne']
  refine Finset.sum_bij (fun ξ _ ↦ stdAddChar ξ) ?_ (fun _ _ _ _ h ↦ injective_stdAddChar h)
    ?_ (fun _ _ ↦ rfl)
  · intro ξ hξ
    rw [mem_gcdStratum_iff] at hξ
    set k := ξ.val / r
    have hξk : r * k = ξ.val := Nat.mul_div_cancel' (hξ ▸ Nat.gcd_dvd_left ξ.val N)
    have hcop : k.Coprime d := Nat.coprime_iff_gcd_eq_one.mpr <|
      Nat.eq_of_mul_eq_mul_left hr_pos (by rw [← Nat.gcd_mul_left, hξk, hrd, hξ, mul_one])
    rw [show stdAddChar ξ = Complex.exp (2 * π * Complex.I * (k / d)) by
      rw [← hcast_exp k, hξk, natCast_zmod_val], mem_primitiveRoots hd_pos]
    exact Complex.isPrimitiveRoot_exp_of_coprime k d hd_pos.ne' hcop
  · intro ζ hζ
    obtain ⟨k, hk_lt, hcop, rfl⟩ :=
      (Complex.isPrimitiveRoot_iff ζ d hd_pos.ne').mp ((mem_primitiveRoots hd_pos).mp hζ)
    have hlt_N : r * k < N := (Nat.mul_lt_mul_of_pos_left hk_lt hr_pos).trans_eq hrd
    refine ⟨((r * k : ℕ) : ZMod N), ?_, hcast_exp k⟩
    rw [mem_gcdStratum_iff, val_natCast_of_lt hlt_N, ← hrd, Nat.gcd_mul_left,
      hcop.gcd_eq_one, mul_one]

/-- **Four-multiset Fourier–cyclotomic box-product identity**: for $N \ne 0$ and weighted multisets
$w_A, w_B, w_C, w_D : \mathbb{Z}/N\mathbb{Z} \to \mathbb{Z}$,
$\langle \mathbb{W}_A^N[w_C], \mathbb{W}_B^N[w_D] \rangle_N = \sum_{d \mid N} \frac{1}{N \varphi(d)}
\bigl(\sum_{\zeta \in \mu_d^*} W_A(\zeta)\overline{W_C(\zeta)}\bigr)
\bigl(\sum_{\zeta \in \mu_d^*} W_B(\zeta)\overline{W_D(\zeta)}\bigr)$. -/
theorem boxInner_pairMultisetBox_eq_sum_cyclotomicPairSum {N : ℕ} [NeZero N]
    (wA wB wC wD : ZMod N → ℤ) :
    ((boxInner N (pairMultisetBox N wA wC) (pairMultisetBox N wB wD) : ℝ) : ℂ) =
      ∑ d ∈ N.divisors,
        (1 / ((N : ℂ) * (Nat.totient d : ℂ))) *
          cyclotomicPairSum d (maskPoly wA) (maskPoly wC) *
          cyclotomicPairSum d (maskPoly wB) (maskPoly wD) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set F : ZMod N → ℂ := fun ξ ↦
    Polynomial.aeval (stdAddChar ξ) (maskPoly wA) *
      star (Polynomial.aeval (stdAddChar ξ) (maskPoly wC))
  set G : ZMod N → ℂ := fun ξ' ↦
    Polynomial.aeval (stdAddChar ξ') (maskPoly wB) *
      star (Polynomial.aeval (stdAddChar ξ') (maskPoly wD))
  rw [boxInner_def, Complex.ofReal_sum]
  have hcast_m : ∀ m ∈ N.divisors,
      ((pairMultisetBox N wA wC m * pairMultisetBox N wB wD m /
        (Nat.totient (N / m) : ℝ) : ℝ) : ℂ) =
      ((N : ℂ)⁻¹ * ∑ ξ : ZMod N, F ξ * (PaperLib.Nat.ramanujanSum (N / m) ξ.val : ℂ)) *
        ((N : ℂ)⁻¹ * ∑ ξ' : ZMod N, G ξ' * (PaperLib.Nat.ramanujanSum (N / m) ξ'.val : ℂ)) /
        (Nat.totient (N / m) : ℂ) := fun m hm ↦ by
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
      pairMultisetBox_cast_eq_sum_dft wA wC (Nat.dvd_of_mem_divisors hm),
      pairMultisetBox_cast_eq_sum_dft wB wD (Nat.dvd_of_mem_divisors hm)]
  rw [Finset.sum_congr rfl hcast_m, sum_divisors_div_self (NeZero.ne N) (fun v ↦
    ((N : ℂ)⁻¹ * ∑ ξ : ZMod N, F ξ * (PaperLib.Nat.ramanujanSum v ξ.val : ℂ)) *
      ((N : ℂ)⁻¹ * ∑ ξ' : ZMod N, G ξ' * (PaperLib.Nat.ramanujanSum v ξ'.val : ℂ)) /
      (Nat.totient v : ℂ))]
  have hexpand :
      (∑ v ∈ N.divisors,
          ((N : ℂ)⁻¹ * ∑ ξ : ZMod N, F ξ * (PaperLib.Nat.ramanujanSum v ξ.val : ℂ)) *
            ((N : ℂ)⁻¹ * ∑ ξ' : ZMod N, G ξ' * (PaperLib.Nat.ramanujanSum v ξ'.val : ℂ)) /
            (Nat.totient v : ℂ)) =
        (N : ℂ)⁻¹ * (N : ℂ)⁻¹ * ∑ ξ : ZMod N, ∑ ξ' : ZMod N,
          F ξ * G ξ' *
            (∑ v ∈ N.divisors,
              (PaperLib.Nat.ramanujanSum v ξ.val : ℂ) * (PaperLib.Nat.ramanujanSum v ξ'.val : ℂ) /
                (Nat.totient v : ℂ)) := by
    have hterm : ∀ v ∈ N.divisors,
        ((N : ℂ)⁻¹ * ∑ ξ : ZMod N, F ξ * (PaperLib.Nat.ramanujanSum v ξ.val : ℂ)) *
            ((N : ℂ)⁻¹ * ∑ ξ' : ZMod N, G ξ' * (PaperLib.Nat.ramanujanSum v ξ'.val : ℂ)) /
            (Nat.totient v : ℂ) =
          (N : ℂ)⁻¹ * (N : ℂ)⁻¹ * ∑ ξ : ZMod N, ∑ ξ' : ZMod N,
            F ξ * G ξ' *
              ((PaperLib.Nat.ramanujanSum v ξ.val : ℂ) * (PaperLib.Nat.ramanujanSum v ξ'.val : ℂ) /
                (Nat.totient v : ℂ)) := by
      intro v _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ξ' _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ξ' _ ↦ by rw [Finset.mul_sum]
  rw [hexpand]
  have hortho : ∀ ξ ξ' : ZMod N,
      (∑ v ∈ N.divisors,
          (PaperLib.Nat.ramanujanSum v ξ.val : ℂ) * (PaperLib.Nat.ramanujanSum v ξ'.val : ℂ) /
            (Nat.totient v : ℂ)) =
        if Nat.gcd ξ.val N = Nat.gcd ξ'.val N then
          (N : ℂ) / (Nat.totient (N / Nat.gcd ξ.val N) : ℂ)
        else 0 := fun ξ ξ' ↦ by
    have hR := congrArg Complex.ofReal (sum_divisors_ramanujanSum_mul_div_totient ξ ξ')
    simpa only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_natCast, apply_ite Complex.ofReal, Complex.ofReal_zero] using hR
  simp_rw [hortho]
  have hfiber :
      (∑ ξ : ZMod N, ∑ ξ' : ZMod N,
          F ξ * G ξ' *
            (if Nat.gcd ξ.val N = Nat.gcd ξ'.val N then
              (N : ℂ) / (Nat.totient (N / Nat.gcd ξ.val N) : ℂ)
            else 0)) =
        ∑ r ∈ N.divisors,
          (N : ℂ) / (Nat.totient (N / r) : ℂ) *
            (∑ ξ ∈ gcdStratum N r, F ξ) * (∑ ξ' ∈ gcdStratum N r, G ξ') := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := N.divisors)
      (g := fun ξ : ZMod N ↦ Nat.gcd ξ.val N)
      (fun _ _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, NeZero.ne N⟩)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hinner : ∀ ξ ∈ Finset.univ.filter (fun ξ : ZMod N ↦ Nat.gcd ξ.val N = r),
        (∑ ξ' : ZMod N, F ξ * G ξ' *
            (if Nat.gcd ξ.val N = Nat.gcd ξ'.val N then
              (N : ℂ) / (Nat.totient (N / Nat.gcd ξ.val N) : ℂ)
            else 0)) =
          (N : ℂ) / (Nat.totient (N / r) : ℂ) * F ξ * ∑ ξ' ∈ gcdStratum N r, G ξ' := by
      intro ξ hξ
      rw [(Finset.mem_filter.mp hξ).2, gcdStratum_def, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ξ' _ ↦ ?_
      by_cases h' : Nat.gcd ξ'.val N = r
      · simp only [h', ↓reduceIte]; ring
      · simp [h', Ne.symm h']
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Finset.mul_sum, gcdStratum_def]
  rw [hfiber, Finset.mul_sum, ← sum_divisors_div_self (NeZero.ne N) (fun d ↦
    (1 / ((N : ℂ) * (Nat.totient d : ℂ))) *
      cyclotomicPairSum d (maskPoly wA) (maskPoly wC) *
      cyclotomicPairSum d (maskPoly wB) (maskPoly wD))]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hd_mem : N / r ∈ N.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hr), NeZero.ne N⟩
  have hr_eq : N / (N / r) = r := Nat.div_div_self (Nat.dvd_of_mem_divisors hr) (NeZero.ne N)
  have hF : ∑ ξ ∈ gcdStratum N r, F ξ =
      cyclotomicPairSum (N / r) (maskPoly wA) (maskPoly wC) := by
    conv_lhs => rw [← hr_eq]
    exact sum_gcdStratum_eq_sum_primitiveRoots hd_mem
      (fun ζ ↦ Polynomial.aeval ζ (maskPoly wA) * star (Polynomial.aeval ζ (maskPoly wC)))
  have hG : ∑ ξ' ∈ gcdStratum N r, G ξ' =
      cyclotomicPairSum (N / r) (maskPoly wB) (maskPoly wD) := by
    conv_lhs => rw [← hr_eq]
    exact sum_gcdStratum_eq_sum_primitiveRoots hd_mem
      (fun ζ ↦ Polynomial.aeval ζ (maskPoly wB) * star (Polynomial.aeval ζ (maskPoly wD)))
  rw [hF, hG]
  have htot_ne : (Nat.totient (N / r) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hd_mem)).ne'
  field_simp [hN0, htot_ne]

/-- Symmetric real Fourier–cyclotomic box-product identity for weighted multisets:
$\langle \mathbb{W}_A^N[w_A], \mathbb{W}_B^N[w_B] \rangle_N =
\sum_{d \mid N} \frac{\mathcal{E}_d(W_A)\,\mathcal{E}_d(W_B)}{N \varphi(d)}$. -/
theorem boxInner_pairMultisetBox_self_eq_sum_cyclotomicEnergy {N : ℕ} [NeZero N]
    (wA wB : ZMod N → ℤ) :
    boxInner N (pairMultisetBox N wA wA) (pairMultisetBox N wB wB) =
      ∑ d ∈ N.divisors,
        cyclotomicEnergy d (maskPoly wA) * cyclotomicEnergy d (maskPoly wB) /
          ((N : ℝ) * (Nat.totient d : ℝ)) := by
  apply Complex.ofReal_injective
  rw [boxInner_pairMultisetBox_eq_sum_cyclotomicPairSum wA wB wA wB, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [cyclotomicPairSum_self, cyclotomicPairSum_self]; push_cast; ring

/-- Four-set Fourier–cyclotomic box-product identity at scale $N \mid M$ ($M, N \ne 0$). -/
theorem boxInner_pairSetBox_eq_sum_cyclotomicPairSum {M N : ℕ} [NeZero M] [NeZero N]
    (hN : N ∣ M) (A B C D : Finset (ZMod M)) :
    ((boxInner N (pairSetBox N A C) (pairSetBox N B D) : ℝ) : ℂ) =
      ∑ d ∈ N.divisors,
        (1 / ((N : ℂ) * (Nat.totient d : ℂ))) *
          cyclotomicPairSum d (setMaskPoly A) (setMaskPoly C) *
          cyclotomicPairSum d (setMaskPoly B) (setMaskPoly D) := by
  rw [funext (pairSetBox_eq_pairMultisetBox hN A C),
    funext (pairSetBox_eq_pairMultisetBox hN B D),
    boxInner_pairMultisetBox_eq_sum_cyclotomicPairSum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [cyclotomicPairSum_maskPoly_inducedWeight hN (Nat.dvd_of_mem_divisors hd),
    cyclotomicPairSum_maskPoly_inducedWeight hN (Nat.dvd_of_mem_divisors hd),
    setMaskPoly_eq_maskPoly, setMaskPoly_eq_maskPoly, setMaskPoly_eq_maskPoly,
    setMaskPoly_eq_maskPoly]

/-- Symmetric real Fourier–cyclotomic box-product identity for finite subsets at scale $N \mid M$:
$\langle \mathbb{A}^N[A], \mathbb{B}^N[B] \rangle_N =
\sum_{d \mid N} \frac{\mathcal{E}_d(A)\,\mathcal{E}_d(B)}{N \varphi(d)}$. -/
theorem boxInner_pairSetBox_self_eq_sum_cyclotomicEnergy {M N : ℕ} [NeZero M] [NeZero N]
    (hN : N ∣ M) (A B : Finset (ZMod M)) :
    boxInner N (pairSetBox N A A) (pairSetBox N B B) =
      ∑ d ∈ N.divisors,
        cyclotomicEnergy d (setMaskPoly A) * cyclotomicEnergy d (setMaskPoly B) /
          ((N : ℝ) * (Nat.totient d : ℝ)) := by
  apply Complex.ofReal_injective
  rw [boxInner_pairSetBox_eq_sum_cyclotomicPairSum hN A B A B, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [cyclotomicPairSum_self, cyclotomicPairSum_self]; push_cast; ring

end FourierCyclotomicIdentity

/-! ### Box-Product Characterization of Cyclic Tilings, Box Span, and Sands's Theorem -/

section BoxTilingAndSands

/-- Forward box-product identity for cyclic tilings: if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$
($M \ne 0$) and $N \mid M$, then $\langle \mathbb{A}^N[x], \mathbb{B}^N[y] \rangle_N =
\frac{|A|\,|B|}{N}$ for all $x, y \in \mathbb{Z}/M\mathbb{Z}$. -/
theorem IsTiling.boxInner_setBox_eq_card_mul_div {M N : ℕ} [NeZero M] (hN : N ∣ M)
    {A B : Finset (ZMod M)} (h : IsTiling A B) (x y : ZMod M) :
    boxInner N (setBox N A x) (setBox N B y) = (A.card : ℝ) * (B.card : ℝ) / (N : ℝ) := by
  have : NeZero N := ⟨(Nat.pos_of_dvd_of_pos hN (NeZero.pos M)).ne'⟩
  apply Complex.ofReal_injective
  rw [← pairSetBox_singleton_right N A x, ← pairSetBox_singleton_right N B y,
    boxInner_pairSetBox_eq_sum_cyclotomicPairSum hN A B {x} {y}]
  have h1_mem : 1 ∈ N.divisors := Nat.mem_divisors.mpr ⟨one_dvd N, NeZero.ne N⟩
  rw [Finset.sum_eq_single 1]
  · simp; ring
  · intro d hd hd1
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    rcases h.cyclotomic_dvd_or ((Nat.dvd_of_mem_divisors hd).trans hN) hd1 with hA | hB
    · rw [cyclotomicPairSum_eq_zero_of_cyclotomic_dvd_left hd_pos hA, mul_zero, zero_mul]
    · rw [cyclotomicPairSum_eq_zero_of_cyclotomic_dvd_left hd_pos hB, mul_zero]
  · exact fun hmem ↦ absurd h1_mem hmem

/-- Forward box-product identity for cyclic tilings: if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$
($M \ne 0$) and $N \mid M$, then $\langle \mathbb{A}^N[x], \mathbb{B}^N[y] \rangle_N = M / N$
for all $x, y \in \mathbb{Z}/M\mathbb{Z}$. -/
theorem IsTiling.boxInner_setBox {M N : ℕ} [NeZero M] (hN : N ∣ M) {A B : Finset (ZMod M)}
    (h : IsTiling A B) (x y : ZMod M) :
    boxInner N (setBox N A x) (setBox N B y) = (M : ℝ) / (N : ℝ) := by
  rw [h.boxInner_setBox_eq_card_mul_div hN x y, ← Nat.cast_mul, h.card_mul_card]

/-- At full period $N = M$, every cyclic tiling $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ satisfies
$\langle \mathbb{A}^M[x], \mathbb{B}^M[y] \rangle_M = 1$ for all
$x, y \in \mathbb{Z}/M\mathbb{Z}$. -/
@[simp]
theorem IsTiling.boxInner_setBox_self {M : ℕ} [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B) (x y : ZMod M) :
    boxInner M (setBox M A x) (setBox M B y) = 1 := by
  rw [h.boxInner_setBox dvd_rfl x y, div_self (Nat.cast_ne_zero.mpr (NeZero.ne M))]

/-- Converse box-product criterion for cyclic tilings: if $|A|\,|B| = M$ ($M \ne 0$) and
$\langle \mathbb{A}^M[a], \mathbb{B}^M[b] \rangle_M = 1$ for all $a \in A$ and $b \in B$, then
$A \oplus B = \mathbb{Z}/M\mathbb{Z}$. -/
theorem isTiling_of_card_mul_and_boxInner_eq_one {M : ℕ} [NeZero M] {A B : Finset (ZMod M)}
    (hcard : A.card * B.card = M)
    (hbox : ∀ a ∈ A, ∀ b ∈ B, boxInner M (setBox M A a) (setBox M B b) = 1) :
    IsTiling A B := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hpair : boxInner M (pairSetBox M A A) (pairSetBox M B B) = (M : ℝ) := by
    rw [pairSetBox_eq_sum_setBox, pairSetBox_eq_sum_setBox, boxInner_sum_left]
    have hsum : (∑ a ∈ A, boxInner M (setBox M A a) (∑ b ∈ B, setBox M B b)) =
        ∑ a ∈ A, ∑ _b ∈ B, (1 : ℝ) :=
      Finset.sum_congr rfl fun a ha ↦ by
        rw [boxInner_sum_right]; exact Finset.sum_congr rfl fun b hb ↦ hbox a ha b hb
    rw [hsum]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_mul, hcard]
  rw [boxInner_pairSetBox_self_eq_sum_cyclotomicEnergy dvd_rfl A B] at hpair
  have h1_mem : 1 ∈ M.divisors := Nat.mem_divisors.mpr ⟨one_dvd M, NeZero.ne M⟩
  rw [← Finset.add_sum_erase _ _ h1_mem] at hpair
  have h1_term :
      cyclotomicEnergy 1 (setMaskPoly A) * cyclotomicEnergy 1 (setMaskPoly B) /
          ((M : ℝ) * (Nat.totient 1 : ℝ)) = (M : ℝ) := by
    have hcardR : (A.card : ℝ) * (B.card : ℝ) = (M : ℝ) := by exact_mod_cast hcard
    simp only [cyclotomicEnergy_one, eval_one_setMaskPoly, Int.cast_natCast, Nat.totient_one,
      Nat.cast_one, mul_one]
    calc (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 / (M : ℝ)
        = ((A.card : ℝ) * (B.card : ℝ)) ^ 2 / (M : ℝ) := by ring
      _ = (M : ℝ) ^ 2 / (M : ℝ) := by rw [hcardR]
      _ = (M : ℝ) := by field_simp [hM_ne]
  rw [h1_term, add_eq_left] at hpair
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun d _ ↦
    div_nonneg (mul_nonneg (cyclotomicEnergy_nonneg d _) (cyclotomicEnergy_nonneg d _))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).mp hpair
  rw [isTiling_iff_card_and_cyclotomic_dvd]
  refine ⟨hcard, fun d hd hd1 ↦ ?_⟩
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hden_ne : (M : ℝ) * (Nat.totient d : ℝ) ≠ 0 :=
    mul_ne_zero hM_ne (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd_pos).ne')
  have hprod0 := (div_eq_zero_iff.mp (hall_zero d (Finset.mem_erase.mpr ⟨hd1, hd⟩))).resolve_right
    hden_ne
  rcases mul_eq_zero.mp hprod0 with hA0 | hB0
  · exact dvd_mul_of_dvd_left ((cyclotomicEnergy_eq_zero_iff hd_pos _).mp hA0) _
  · exact dvd_mul_of_dvd_right ((cyclotomicEnergy_eq_zero_iff hd_pos _).mp hB0) _

/-- Box-product characterization of cyclic tilings: for $M \ne 0$,
$A \oplus B = \mathbb{Z}/M\mathbb{Z}$ if and only if $|A|\,|B| = M$ and
$\langle \mathbb{A}^M[a], \mathbb{B}^M[b] \rangle_M = 1$ for all $a \in A$ and $b \in B$. -/
theorem isTiling_iff_card_mul_and_boxInner_eq_one {M : ℕ} [NeZero M] {A B : Finset (ZMod M)} :
    IsTiling A B ↔
      A.card * B.card = M ∧
        ∀ a ∈ A, ∀ b ∈ B, boxInner M (setBox M A a) (setBox M B b) = 1 :=
  ⟨fun h ↦ ⟨h.card_mul_card, fun a _ b _ ↦ h.boxInner_setBox_self a b⟩,
    fun ⟨hcard, hbox⟩ ↦ isTiling_of_card_mul_and_boxInner_eq_one hcard hbox⟩

/-- The real linear span $\mathcal{L}^N(A) = \mathrm{span}_{\mathbb{R}}\{\mathbb{A}^N[x] :
x \in \mathbb{Z}/M\mathbb{Z}\}$ of the $N$-boxes of $A \subseteq \mathbb{Z}/M\mathbb{Z}$. -/
def setBoxSpan {M : ℕ} (N : ℕ) (A : Finset (ZMod M)) : Submodule ℝ (ℕ → ℝ) :=
  Submodule.span ℝ (Set.range (setBox N A))

theorem setBoxSpan_def {M : ℕ} (N : ℕ) (A : Finset (ZMod M)) :
    setBoxSpan N A = Submodule.span ℝ (Set.range (setBox N A)) :=
  rfl

/-- Every $N$-box `setBox N A x` lies in the box span `setBoxSpan N A`. -/
theorem setBox_mem_setBoxSpan {M : ℕ} (N : ℕ) (A : Finset (ZMod M)) (x : ZMod M) :
    setBox N A x ∈ setBoxSpan N A :=
  Submodule.subset_span ⟨x, rfl⟩

/-- **Bilinear box-span identity**: if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$) and
$N \mid M$, then $\langle u, v \rangle_N = \frac{1}{N} \Sigma(u)\,\Sigma(v)$ for all
$u \in \mathcal{L}^N(A)$ and $v \in \mathcal{L}^N(B)$. -/
theorem IsTiling.boxInner_eq_boxEntrySum_mul_div {M N : ℕ} [NeZero M] (hN : N ∣ M)
    {A B : Finset (ZMod M)} (h : IsTiling A B) {u v : ℕ → ℝ}
    (hu : u ∈ setBoxSpan N A) (hv : v ∈ setBoxSpan N B) :
    boxInner N u v = boxEntrySum N u * boxEntrySum N v / (N : ℝ) := by
  have : NeZero N := ⟨(Nat.pos_of_dvd_of_pos hN (NeZero.pos M)).ne'⟩
  have hgen : ∀ y : ZMod M,
      boxInner N u (setBox N B y) =
        boxEntrySum N u * boxEntrySum N (setBox N B y) / (N : ℝ) := fun y ↦ by
    refine Submodule.span_induction (p := fun w _ ↦
      boxInner N w (setBox N B y) =
        boxEntrySum N w * boxEntrySum N (setBox N B y) / (N : ℝ)) ?_ (by simp)
      (fun _ _ _ _ hw₁ hw₂ ↦ by rw [boxInner_add_left, boxEntrySum_add, hw₁, hw₂]; ring)
      (fun _ _ _ hw ↦ by rw [boxInner_smul_left, boxEntrySum_smul, hw]; ring) hu
    rintro _ ⟨x, rfl⟩
    rw [h.boxInner_setBox_eq_card_mul_div hN x y, boxEntrySum_setBox, boxEntrySum_setBox]
  refine Submodule.span_induction (p := fun w _ ↦
    boxInner N u w = boxEntrySum N u * boxEntrySum N w / (N : ℝ)) ?_ (by simp)
    (fun _ _ _ _ hw₁ hw₂ ↦ by rw [boxInner_add_right, boxEntrySum_add, hw₁, hw₂]; ring)
    (fun _ _ _ hw ↦ by rw [boxInner_smul_right, boxEntrySum_smul, hw]; ring) hv
  rintro _ ⟨y, rfl⟩; exact hgen y

/-- Forward direction of Sands's divisor exclusion theorem: if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$
($M \ne 0$), then $\mathrm{Div}(A) \cap \mathrm{Div}(B) = \{M\}$. -/
theorem IsTiling.divSet_inter_eq_singleton {M : ℕ} [NeZero M] {A B : Finset (ZMod M)}
    (h : IsTiling A B) :
    divSet A ∩ divSet B = {M} := by
  have hpair : boxInner M (pairSetBox M A A) (pairSetBox M B B) = (M : ℝ) := by
    rw [pairSetBox_eq_sum_setBox, pairSetBox_eq_sum_setBox, boxInner_sum_left]
    have hsum : (∑ a ∈ A, boxInner M (setBox M A a) (∑ b ∈ B, setBox M B b)) =
        ∑ _a ∈ A, ∑ _b ∈ B, (1 : ℝ) :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [boxInner_sum_right]; exact Finset.sum_congr rfl fun b _ ↦ h.boxInner_setBox_self a b
    rw [hsum]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_mul, h.card_mul_card]
  have hM_mem : M ∈ M.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, NeZero.ne M⟩
  rw [boxInner_def, ← Finset.add_sum_erase _ _ hM_mem, Nat.div_self (NeZero.pos M),
    Nat.totient_one, Nat.cast_one, div_one, pairSetBox_self_top, pairSetBox_self_top,
    ← Nat.cast_mul, h.card_mul_card, add_eq_left] at hpair
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
    div_nonneg (mul_nonneg (pairSetBox_nonneg M A A m) (pairSetBox_nonneg M B B m))
      (Nat.cast_nonneg _)).mp hpair
  ext m
  simp only [Finset.mem_inter, Finset.mem_singleton]
  refine ⟨fun ⟨hmA, hmB⟩ ↦ ?_, ?_⟩
  · by_contra hne
    have hm_mem : m ∈ M.divisors := divSet_subset_divisors A hmA
    have hq_pos : 0 < M / m :=
      Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) (Nat.dvd_of_mem_divisors hm_mem))
        (Nat.pos_of_mem_divisors hm_mem)
    have htot_ne : (Nat.totient (M / m) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq_pos).ne'
    have hprod0 :=
      (div_eq_zero_iff.mp (hall_zero m (Finset.mem_erase.mpr ⟨hne, hm_mem⟩))).resolve_right htot_ne
    exact (mul_pos ((pairSetBox_self_pos_iff_mem_divSet A m).mpr hmA)
      ((pairSetBox_self_pos_iff_mem_divSet B m).mpr hmB)).ne' hprod0
  · rintro rfl
    exact ⟨self_mem_divSet_of_nonempty h.nonempty_left,
      self_mem_divSet_of_nonempty h.nonempty_right⟩

/-- **Sands's divisor exclusion theorem**: for $M \ne 0$ and finite subsets
$A, B \subseteq \mathbb{Z}/M\mathbb{Z}$, $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ if and only if
$|A|\,|B| = M$ and $\mathrm{Div}(A) \cap \mathrm{Div}(B) = \{M\}$. -/
theorem isTiling_iff_card_mul_and_divSet_inter {M : ℕ} [NeZero M] {A B : Finset (ZMod M)} :
    IsTiling A B ↔ A.card * B.card = M ∧ divSet A ∩ divSet B = {M} := by
  refine ⟨fun h ↦ ⟨h.card_mul_card, h.divSet_inter_eq_singleton⟩, fun ⟨hcard, hinter⟩ ↦ ?_⟩
  rw [isTiling_iff_isComplement]
  change Function.Bijective
    (fun p : ↥(A : Set (ZMod M)) × ↥(B : Set (ZMod M)) ↦ p.1.val + p.2.val)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Fintype.card_coe, ZMod.card, hcard]⟩
  rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ hsum
  dsimp only at hsum
  have hdiff : a₁ - a₂ = b₂ - b₁ := by rw [sub_eq_sub_iff_add_eq_add, hsum, add_comm]
  have hgcd : Nat.gcd (a₁ - a₂).val M = M := by
    have hmem : Nat.gcd (a₁ - a₂).val M ∈ divSet A ∩ divSet B :=
      Finset.mem_inter.mpr ⟨mem_divSet_iff.mpr ⟨a₁, ha₁, a₂, ha₂, rfl⟩,
        mem_divSet_iff.mpr ⟨b₂, hb₂, b₁, hb₁, by rw [← hdiff]⟩⟩
    rwa [hinter, Finset.mem_singleton] at hmem
  have ha_eq : a₁ = a₂ := sub_eq_zero.mp ((val_eq_zero _).mp
    (Nat.eq_zero_of_dvd_of_lt (Nat.gcd_eq_right_iff_dvd.mp hgcd) (val_lt _)))
  have hb_eq : b₁ = b₂ := add_left_cancel (ha_eq ▸ hsum)
  exact Prod.ext (Subtype.ext ha_eq) (Subtype.ext hb_eq)

/-- Concrete `[Nontrivial]` positive witness for Sands's theorem and the box-product tiling
characterization on `ZMod 6`: $A = \{0, 3\}$ and $B = \{0, 1, 2\}$ satisfy $A \oplus B =
\mathbb{Z}/6\mathbb{Z}$, $\mathrm{Div}(A) \cap \mathrm{Div}(B) = \{6\}$, and
$\langle \mathbb{A}^6[x], \mathbb{B}^6[y] \rangle_6 = 1$ for all
$x, y \in \mathbb{Z}/6\mathbb{Z}$. -/
theorem sands_divSet_inter_zmod_six_witness :
    ∃ A B : Finset (ZMod 6), A.card = 2 ∧ B.card = 3 ∧ IsTiling A B ∧
      divSet A ∩ divSet B = {6} ∧
      ∀ x y : ZMod 6, boxInner 6 (setBox 6 A x) (setBox 6 B y) = 1 := by
  obtain ⟨A, B, hA, hB, htil, _, _⟩ := isTiling_pair_zmod_six
  exact ⟨A, B, hA, hB, htil, htil.divSet_inter_eq_singleton,
    fun x y ↦ htil.boxInner_setBox_self x y⟩

/-- Concrete `[Nontrivial]` negative witness for Sands's theorem on `ZMod 6`:
$A' = \{0, 2\}$ and $B = \{0, 1, 2\}$ satisfy $|A'|\,|B| = 6$ yet share divisor $2 \in
\mathrm{Div}(A') \cap \mathrm{Div}(B)$, so $\mathrm{Div}(A') \cap \mathrm{Div}(B) \ne \{6\}$ and
$\neg\,\mathrm{IsTiling}\,A'\,B$. -/
theorem not_isTiling_divSet_inter_zmod_six_witness :
    ∃ A B : Finset (ZMod 6), A.card * B.card = 6 ∧ 2 ∈ divSet A ∩ divSet B ∧
      divSet A ∩ divSet B ≠ {6} ∧ ¬ IsTiling A B := by
  let A : Finset (ZMod 6) := {0, 2}
  let B : Finset (ZMod 6) := {0, 1, 2}
  have h2 : 2 ∈ divSet A ∩ divSet B := Finset.mem_inter.mpr
    ⟨mem_divSet_iff.mpr ⟨2, by decide, 0, by decide, by decide⟩,
      mem_divSet_iff.mpr ⟨2, by decide, 0, by decide, by decide⟩⟩
  have hne : divSet A ∩ divSet B ≠ {6} := fun h ↦ by
    rw [h, Finset.mem_singleton] at h2; exact absurd h2 (by decide)
  exact ⟨A, B, by decide, h2, hne, fun htil ↦ hne htil.divSet_inter_eq_singleton⟩

end BoxTilingAndSands

end ZMod
