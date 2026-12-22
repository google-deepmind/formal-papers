module

public import PaperLib.Analysis.Subadditive.PositiveFekete

/-!
# Cone-Restricted de Bruijn–Erdős Subadditivity

In their study of linear and quadratic recursion formulas, de Bruijn and Erdős (1952) proved
that Fekete's convergence of $a(n)/n$ to $\inf_{n \ge 1} a(n)/n$ persists when subadditivity
$a(n + m) \le a(n) + a(m)$ is assumed only on the diagonal cone $n/2 \le m \le 2n$ ($n, m \ge 1$).
This module develops:

1. **Cone-restricted subadditivity and closure**: `Subadditive.IsDeBruijnErdosSubadditive`,
   `_def`/`_iff` APIs, real cone equivalences, implications from `Subadditive.PosSubadditive` and
   `Subadditive`, convex-cone and maximum closure, and norm composition.
2. **Multiples and dyadic peel reduction**: `Subadditive.IsDeBruijnErdosSubadditive.apply_mul_le`,
   `Subadditive.IsDeBruijnErdosSubadditive.peel_step_le`, and
   `Subadditive.IsDeBruijnErdosSubadditive.exists_mul_add_le`.
3. **de Bruijn–Erdős convergence theorems**: `Subadditive.deBruijnErdosLim`, upper-limit
   absorption, bounded-below and nonnegative real convergence, and unconditional `EReal`
   convergence.
4. **Non-vacuity and separation witnesses**: `Subadditive.deBruijnErdosSepSeq`, separation from
   `Subadditive.PosSubadditive`, exact limit $-1$, and the quadratic counterexample.

## Main declarations

* `Subadditive.IsDeBruijnErdosSubadditive`, `Subadditive.isDeBruijnErdosSubadditive_iff_real`,
  `Subadditive.isDeBruijnErdosSubadditive_iff_real_of_left_pos`,
  `Subadditive.PosSubadditive.isDeBruijnErdosSubadditive`, `Subadditive.isDeBruijnErdosSubadditive`,
  `Subadditive.isDeBruijnErdosSubadditive_norm_of_norm_add_le`.
* `Subadditive.IsDeBruijnErdosSubadditive.apply_mul_le`,
  `Subadditive.IsDeBruijnErdosSubadditive.peel_step_le`,
  `Subadditive.IsDeBruijnErdosSubadditive.exists_mul_add_le`.
* `Subadditive.deBruijnErdosLim`, `Subadditive.deBruijnErdosLim_le_div`,
  `Subadditive.IsDeBruijnErdosSubadditive.eventually_div_lt_of_div_lt`,
  `Subadditive.IsDeBruijnErdosSubadditive.tendsto_div`,
  `Subadditive.IsDeBruijnErdosSubadditive.tendsto_div_of_nonneg`,
  `Subadditive.IsDeBruijnErdosSubadditive.tendsto_ereal_div`.
* `Subadditive.deBruijnErdosSepSeq`, `Subadditive.isDeBruijnErdosSubadditive_deBruijnErdosSepSeq`,
  `Subadditive.not_posSubadditive_deBruijnErdosSepSeq`,
  `Subadditive.exists_isDeBruijnErdosSubadditive_not_posSubadditive`,
  `Subadditive.deBruijnErdosLim_deBruijnErdosSepSeq`,
  `Subadditive.not_isDeBruijnErdosSubadditive_sq`.

## References

* Aleksei Kulikov, Feng Shao, *Fekete's lemma in Banach spaces*, arXiv:2411.17380 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace Subadditive

/-! ### 1. Cone-restricted subadditivity and algebraic closure -/

section ConeSubadditive

/-- A sequence $a : \mathbb{N} \to \mathbb{R}$ is *de Bruijn–Erdős subadditive* if
$a(n + m) \le a(n) + a(m)$ for all $n, m \in \mathbb{N}$ satisfying $1 \le n$, $1 \le m$,
$n \le 2m$, and $m \le 2n$. -/
@[expose] def IsDeBruijnErdosSubadditive (a : ℕ → ℝ) : Prop :=
  ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → n ≤ 2 * m → m ≤ 2 * n → a (n + m) ≤ a n + a m

/-- Definitional equality expanding `Subadditive.IsDeBruijnErdosSubadditive a`. -/
theorem isDeBruijnErdosSubadditive_def (a : ℕ → ℝ) :
    IsDeBruijnErdosSubadditive a =
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → n ≤ 2 * m → m ≤ 2 * n → a (n + m) ≤ a n + a m) := rfl

/-- Unfolding equivalence for `Subadditive.IsDeBruijnErdosSubadditive a`. -/
theorem isDeBruijnErdosSubadditive_iff {a : ℕ → ℝ} :
    IsDeBruijnErdosSubadditive a ↔
      ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → n ≤ 2 * m → m ≤ 2 * n → a (n + m) ≤ a n + a m := Iff.rfl

/-- Equivalence between `Subadditive.IsDeBruijnErdosSubadditive a` and the real cone bounds
$n / 2 \le m \le 2n$ for integers $n, m \ge 1$. -/
theorem isDeBruijnErdosSubadditive_iff_real {a : ℕ → ℝ} :
    IsDeBruijnErdosSubadditive a ↔
      ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → (n : ℝ) / 2 ≤ (m : ℝ) → (m : ℝ) ≤ 2 * (n : ℝ) →
        a (n + m) ≤ a n + a m := by
  rw [isDeBruijnErdosSubadditive_iff]
  refine ⟨fun h n m hn hm hnm hmn ↦ h n m hn hm ?_ ?_,
    fun h n m hn hm hnm hmn ↦ h n m hn hm ?_ ?_⟩
  · exact_mod_cast ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hnm).trans_eq (mul_comm _ _)
  · exact_mod_cast hmn
  · refine (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ?_
    have hcast : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnm
    linarith
  · exact_mod_cast hmn

/-- Dropping the explicit lower bound $1 \le m$ in the real cone condition: for $1 \le n$,
$(n : \mathbb{R}) / 2 \le m$ automatically forces $1 \le m$. -/
theorem isDeBruijnErdosSubadditive_iff_real_of_left_pos {a : ℕ → ℝ} :
    IsDeBruijnErdosSubadditive a ↔
      ∀ n m : ℕ, 1 ≤ n → (n : ℝ) / 2 ≤ (m : ℝ) → (m : ℝ) ≤ 2 * (n : ℝ) →
        a (n + m) ≤ a n + a m := by
  rw [isDeBruijnErdosSubadditive_iff_real]
  refine ⟨fun h n m hn hnm hmn ↦ h n m hn ?_ hnm hmn,
    fun h n m hn _ hnm hmn ↦ h n m hn hnm hmn⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    simp only [Nat.cast_zero] at hnm; linarith
  · exact hm

/-- Every positive-index subadditive sequence is de Bruijn–Erdős subadditive. -/
theorem PosSubadditive.isDeBruijnErdosSubadditive {a : ℕ → ℝ} (ha : PosSubadditive a) :
    IsDeBruijnErdosSubadditive a :=
  fun n m hn hm _ _ ↦ posSubadditive_iff.mp ha n m hn hm

/-- Every globally subadditive sequence is de Bruijn–Erdős subadditive. -/
theorem isDeBruijnErdosSubadditive {a : ℕ → ℝ} (ha : Subadditive a) :
    IsDeBruijnErdosSubadditive a :=
  (posSubadditive ha).isDeBruijnErdosSubadditive

/-- The identically zero sequence $0 : \mathbb{N} \to \mathbb{R}$ is de Bruijn–Erdős subadditive. -/
theorem IsDeBruijnErdosSubadditive.zero :
    IsDeBruijnErdosSubadditive (0 : ℕ → ℝ) := fun _ _ _ _ _ _ ↦ by simp

/-- Pointwise sum of two de Bruijn–Erdős subadditive sequences is de Bruijn–Erdős
subadditive. -/
theorem IsDeBruijnErdosSubadditive.add {a b : ℕ → ℝ}
    (ha : IsDeBruijnErdosSubadditive a) (hb : IsDeBruijnErdosSubadditive b) :
    IsDeBruijnErdosSubadditive (a + b) :=
  fun n m hn hm hnm hmn ↦ by
    simpa only [Pi.add_apply, add_add_add_comm] using
      add_le_add (ha n m hn hm hnm hmn) (hb n m hn hm hnm hmn)

/-- Nonnegative scalar multiple of a de Bruijn–Erdős subadditive sequence is de Bruijn–Erdős
subadditive. -/
theorem IsDeBruijnErdosSubadditive.smul_of_nonneg {a : ℕ → ℝ}
    (ha : IsDeBruijnErdosSubadditive a) {c : ℝ} (hc : 0 ≤ c) :
    IsDeBruijnErdosSubadditive (c • a) :=
  fun n m hn hm hnm hmn ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul, mul_add] using
      mul_le_mul_of_nonneg_left (ha n m hn hm hnm hmn) hc

/-- Pointwise maximum of two de Bruijn–Erdős subadditive sequences is de Bruijn–Erdős
subadditive. -/
protected theorem IsDeBruijnErdosSubadditive.max {a b : ℕ → ℝ}
    (ha : IsDeBruijnErdosSubadditive a) (hb : IsDeBruijnErdosSubadditive b) :
    IsDeBruijnErdosSubadditive (fun n ↦ max (a n) (b n)) :=
  fun n m hn hm hnm hmn ↦
    max_le ((ha n m hn hm hnm hmn).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((hb n m hn hm hnm hmn).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- If $v : \mathbb{N} \to E$ into a seminormed abelian group satisfies
$\|v(n + m)\| \le \|v(n) + v(m)\|$ on the de Bruijn–Erdős cone $1 \le n, m$ with $n \le 2m$
and $m \le 2n$, then $n \mapsto \|v(n)\|$ is de Bruijn–Erdős subadditive. -/
theorem isDeBruijnErdosSubadditive_norm_of_norm_add_le
    {E : Type*} [SeminormedAddCommGroup E] {v : ℕ → E}
    (hv : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → n ≤ 2 * m → m ≤ 2 * n → ‖v (n + m)‖ ≤ ‖v n + v m‖) :
    IsDeBruijnErdosSubadditive (fun n ↦ ‖v n‖) :=
  fun n m hn hm hnm hmn ↦ (hv n m hn hm hnm hmn).trans (norm_add_le (v n) (v m))

end ConeSubadditive

/-! ### 2. Multiples and dyadic peel reduction -/

section DyadicPeel

/-- Positive natural-multiple bound $a(rk) \le r \, a(k)$ for $1 \le r, 1 \le k$ and a
de Bruijn–Erdős subadditive sequence $a : \mathbb{N} \to \mathbb{R}$. -/
theorem IsDeBruijnErdosSubadditive.apply_mul_le {a : ℕ → ℝ}
    (ha : IsDeBruijnErdosSubadditive a) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    a (r * k) ≤ (r : ℝ) * a k := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hr1 : r = 1
    · subst hr1; simp
    · have hr2 : 2 ≤ r := by omega
      set r₁ : ℕ := r / 2
      set r₂ : ℕ := r - r / 2
      have hcone1k : r₁ * k ≤ 2 * (r₂ * k) := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right k (by omega)
      have hcone2k : r₂ * k ≤ 2 * (r₁ * k) := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right k (by omega)
      have ih1 := ih r₁ (by omega) (by omega)
      have ih2 := ih r₂ (by omega) (by omega)
      calc a (r * k) = a (r₁ * k + r₂ * k) := by rw [← Nat.add_mul, show r₁ + r₂ = r by omega]
        _ ≤ a (r₁ * k) + a (r₂ * k) :=
            ha (r₁ * k) (r₂ * k) (Nat.mul_pos (by omega) hk) (Nat.mul_pos (by omega) hk)
              hcone1k hcone2k
        _ ≤ (r₁ : ℝ) * a k + (r₂ : ℝ) * a k := add_le_add ih1 ih2
        _ = (r : ℝ) * a k := by
            have hcast : (r₁ : ℝ) + (r₂ : ℝ) = (r : ℝ) := by exact_mod_cast (by omega : r₁ + r₂ = r)
            rw [← add_mul, hcast]

/-- Single dyadic peel step for $1 \le k$ and $4k \le N$: peeling off $m_1 = \lfloor N / (2k)
\rfloor k$ produces $N' = N - m_1$ with $2k \le N' < N$, $N = m_1 + N'$, and
$a(N) \le \lfloor N / (2k) \rfloor a(k) + a(N')$. -/
theorem IsDeBruijnErdosSubadditive.peel_step_le {a : ℕ → ℝ}
    (ha : IsDeBruijnErdosSubadditive a) {k N : ℕ} (hk : 1 ≤ k) (hN : 4 * k ≤ N) :
    2 * k ≤ N - (N / (2 * k)) * k ∧
    N - (N / (2 * k)) * k < N ∧
    N = (N / (2 * k)) * k + (N - (N / (2 * k)) * k) ∧
    a N ≤ ((N / (2 * k) : ℕ) : ℝ) * a k + a (N - (N / (2 * k)) * k) := by
  set q : ℕ := N / (2 * k)
  set m₁ : ℕ := q * k
  set N' : ℕ := N - m₁
  have h2k_pos : 0 < 2 * k := by omega
  have hq_ge : 2 ≤ q := (Nat.le_div_iff_mul_le h2k_pos).mpr (by linarith)
  have hdiv : 2 * m₁ + N % (2 * k) = N := by
    have hdm := Nat.div_add_mod N (2 * k); dsimp only [q, m₁] at *; linarith
  have hmod_lt : N % (2 * k) < 2 * k := Nat.mod_lt N h2k_pos
  have hm₁_ge_2k : 2 * k ≤ m₁ := Nat.mul_le_mul_right k hq_ge
  have hN'_eq : N' = m₁ + N % (2 * k) := by omega
  refine ⟨by omega, by omega, by omega, ?_⟩
  calc a N = a (m₁ + N') := by rw [show N = m₁ + N' by omega]
    _ ≤ a m₁ + a N' := ha m₁ N' (by omega) (by omega) (by omega) (by omega)
    _ ≤ (q : ℝ) * a k + a N' := by gcongr; exact ha.apply_mul_le (by omega) hk

/-- Iterated dyadic peel reduction: for any $1 \le k$ and $4k \le N$, there exist $Q, r \in
\mathbb{N}$ with $1 \le r < 4k$, $N = Q k + r$, and $a(N) \le Q \, a(k) + a(r)$. -/
theorem IsDeBruijnErdosSubadditive.exists_mul_add_le {a : ℕ → ℝ}
    (ha : IsDeBruijnErdosSubadditive a) {k N : ℕ} (hk : 1 ≤ k) (hN : 4 * k ≤ N) :
    ∃ Q r : ℕ, 1 ≤ r ∧ r < 4 * k ∧ N = Q * k + r ∧ a N ≤ (Q : ℝ) * a k + a r := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    obtain ⟨hN'_ge, hN'_lt, hN_eq, ha_le⟩ := ha.peel_step_le hk hN
    set q := N / (2 * k)
    set N' := N - q * k
    by_cases hN'4 : 4 * k ≤ N'
    · obtain ⟨Q', r, hr1, hr4, hN'_eq, ha'_le⟩ := ih N' hN'_lt hN'4
      refine ⟨q + Q', r, hr1, hr4, ?_, ?_⟩
      · rw [hN_eq, hN'_eq]; ring
      · calc a N ≤ (q : ℝ) * a k + a N' := ha_le
          _ ≤ (q : ℝ) * a k + ((Q' : ℝ) * a k + a r) := by gcongr
          _ = ((q + Q' : ℕ) : ℝ) * a k + a r := by push_cast; ring
    · refine ⟨q, N', by omega, by omega, hN_eq, ha_le⟩

end DyadicPeel

/-! ### 3. de Bruijn–Erdős convergence theorems -/

section Convergence

/-- The limiting infimum $\inf_{n \ge 1} a(n) / n$ of a sequence $a : \mathbb{N} \to \mathbb{R}$. -/
@[expose] noncomputable def deBruijnErdosLim (a : ℕ → ℝ) : ℝ :=
  sInf ((fun n : ℕ ↦ a n / (n : ℝ)) '' Set.Ici 1)

/-- Definitional equality expanding `Subadditive.deBruijnErdosLim a`. -/
theorem deBruijnErdosLim_def (a : ℕ → ℝ) :
    deBruijnErdosLim a = sInf ((fun n : ℕ ↦ a n / (n : ℝ)) '' Set.Ici 1) := rfl

/-- Lower-bound property of `Subadditive.deBruijnErdosLim`: when $\{a(n)/n \mid n \ge 1\}$ is
bounded below in $\mathbb{R}$, $\mathrm{deBruijnErdosLim}(a) \le a(n) / n$ for every $n \ge 1$. -/
theorem deBruijnErdosLim_le_div {a : ℕ → ℝ}
    (hbdd : BddBelow ((fun n : ℕ ↦ a n / (n : ℝ)) '' Set.Ici 1)) {n : ℕ} (hn : 1 ≤ n) :
    deBruijnErdosLim a ≤ a n / (n : ℝ) :=
  csInf_le hbdd ⟨n, hn, rfl⟩

/-- Upper-limit absorption: if $a : \mathbb{N} \to \mathbb{R}$ is de Bruijn–Erdős subadditive
and $a(k) / k < L$ for some $k \ge 1$, then $a(N) / N < L$ for all sufficiently large $N$. -/
theorem IsDeBruijnErdosSubadditive.eventually_div_lt_of_div_lt {a : ℕ → ℝ}
    (ha : IsDeBruijnErdosSubadditive a) {k : ℕ} (hk : 1 ≤ k) {L : ℝ}
    (hL : a k / (k : ℝ) < L) : ∀ᶠ N in atTop, a N / (N : ℝ) < L := by
  have hne : (Finset.Ico 1 (4 * k)).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  let M : ℝ := (Finset.Ico 1 (4 * k)).sup' hne a
  let C : ℝ := M + (4 * (k : ℝ)) * |a k / (k : ℝ)|
  have hrem_le : ∀ r : ℕ, 1 ≤ r → r < 4 * k → a r - (r : ℝ) * (a k / (k : ℝ)) ≤ C := by
    intro r hr1 hr4
    have ha_le_M : a r ≤ M := Finset.le_sup' a (Finset.mem_Ico.mpr ⟨hr1, hr4⟩)
    have hr_le : (r : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hr4.le
    have hneg_le : -((r : ℝ) * (a k / (k : ℝ))) ≤ (4 * (k : ℝ)) * |a k / (k : ℝ)| := by
      rw [← mul_neg]
      exact (mul_le_mul_of_nonneg_left (neg_le_abs _) (Nat.cast_nonneg r)).trans
        (mul_le_mul_of_nonneg_right hr_le (abs_nonneg _))
    linarith
  have hC_tend : Tendsto (fun N : ℕ ↦ a k / (k : ℝ) + C / (N : ℝ)) atTop (𝓝 (a k / (k : ℝ))) := by
    have hdiv : Tendsto (fun N : ℕ ↦ C / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add hdiv
  refine ((eventually_ge_atTop (4 * k)).and (hC_tend.eventually (gt_mem_nhds hL))).mono ?_
  intro N ⟨hN4, hNC⟩
  obtain ⟨Q, r, hr1, hr4, hN_eq, ha_le⟩ := ha.exists_mul_add_le hk hN4
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_cast : (N : ℝ) = (Q : ℝ) * (k : ℝ) + (r : ℝ) := by exact_mod_cast hN_eq
  have hQ_eq : (Q : ℝ) = ((N : ℝ) - (r : ℝ)) / (k : ℝ) := by field_simp [hk_pos.ne']; linarith
  have hid : (((Q : ℝ) * a k + a r) / (N : ℝ)) =
      a k / (k : ℝ) + (a r - (r : ℝ) * (a k / (k : ℝ))) / (N : ℝ) := by
    rw [hQ_eq]; field_simp [hk_pos.ne', hN_pos.ne']; ring
  refine lt_of_le_of_lt ?_ hNC
  calc a N / (N : ℝ) ≤ ((Q : ℝ) * a k + a r) / (N : ℝ) := div_le_div_of_nonneg_right ha_le hN_pos.le
    _ = a k / (k : ℝ) + (a r - (r : ℝ) * (a k / (k : ℝ))) / (N : ℝ) := hid
    _ ≤ a k / (k : ℝ) + C / (N : ℝ) := by gcongr; exact hrem_le r hr1 hr4

/-- **de Bruijn–Erdős convergence theorem (real bounded-below form)**: if
$a : \mathbb{N} \to \mathbb{R}$ is de Bruijn–Erdős subadditive and $\{a(n)/n \mid n \ge 1\}$ is
bounded below in $\mathbb{R}$, then $a(n)/n$ converges to `Subadditive.deBruijnErdosLim a`. -/
theorem IsDeBruijnErdosSubadditive.tendsto_div {a : ℕ → ℝ}
    (ha : IsDeBruijnErdosSubadditive a)
    (hbdd : BddBelow ((fun n : ℕ ↦ a n / (n : ℝ)) '' Set.Ici 1)) :
    Tendsto (fun n : ℕ ↦ a n / (n : ℝ)) atTop (𝓝 (deBruijnErdosLim a)) := by
  refine tendsto_order.mpr ⟨fun l hl ↦ ?_, fun L hL ↦ ?_⟩
  · exact (eventually_ge_atTop 1).mono fun n hn ↦ hl.trans_le (deBruijnErdosLim_le_div hbdd hn)
  · have hne : ((fun n : ℕ ↦ a n / (n : ℝ)) '' Set.Ici 1).Nonempty :=
      ⟨a 1 / (1 : ℕ), 1, mem_Ici.mpr le_rfl, rfl⟩
    obtain ⟨_, ⟨k, hk, rfl⟩, hkL⟩ := exists_lt_of_csInf_lt hne hL
    exact ha.eventually_div_lt_of_div_lt hk hkL

/-- **de Bruijn–Erdős convergence theorem (nonnegative form)**: if
$a : \mathbb{N} \to \mathbb{R}$ is de Bruijn–Erdős subadditive and satisfies $0 \le a(n)$ for all
$n \ge 1$, then $0 \le \mathrm{deBruijnErdosLim}(a)$ and $a(n)/n$ converges to
`Subadditive.deBruijnErdosLim a`. -/
theorem IsDeBruijnErdosSubadditive.tendsto_div_of_nonneg {a : ℕ → ℝ}
    (ha : IsDeBruijnErdosSubadditive a) (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ a n) :
    0 ≤ deBruijnErdosLim a ∧
      Tendsto (fun n : ℕ ↦ a n / (n : ℝ)) atTop (𝓝 (deBruijnErdosLim a)) := by
  have hlb : (0 : ℝ) ∈ lowerBounds ((fun n : ℕ ↦ a n / (n : ℝ)) '' Set.Ici 1) := by
    rintro _ ⟨n, hn, rfl⟩
    exact div_nonneg (hnn n hn) (Nat.cast_nonneg n)
  have hbdd : BddBelow ((fun n : ℕ ↦ a n / (n : ℝ)) '' Set.Ici 1) := ⟨0, hlb⟩
  have hne : ((fun n : ℕ ↦ a n / (n : ℝ)) '' Set.Ici 1).Nonempty :=
    ⟨a 1 / (1 : ℕ), 1, mem_Ici.mpr le_rfl, rfl⟩
  exact ⟨le_csInf hne hlb, ha.tendsto_div hbdd⟩

/-- **Unconditional extended-real de Bruijn–Erdős convergence theorem**: for any
de Bruijn–Erdős subadditive sequence $a : \mathbb{N} \to \mathbb{R}$ (allowing $-\infty$),
$a(n)/n$ converges in $[-\infty, \infty]$ to $\inf_{n \ge 1} a(n)/n$. -/
theorem IsDeBruijnErdosSubadditive.tendsto_ereal_div {a : ℕ → ℝ}
    (ha : IsDeBruijnErdosSubadditive a) :
    Tendsto (fun n : ℕ ↦ ((a n / (n : ℝ) : ℝ) : EReal)) atTop
      (𝓝 (⨅ n : {n : ℕ // 1 ≤ n}, ((a n / (n.val : ℝ) : ℝ) : EReal))) := by
  refine tendsto_order.mpr ⟨fun l hl ↦ ?_, fun U hU ↦ ?_⟩
  · exact (eventually_ge_atTop 1).mono fun n hn ↦
      hl.trans_le (iInf_le (fun m : {m : ℕ // 1 ≤ m} ↦ ((a m / (m.val : ℝ) : ℝ) : EReal)) ⟨n, hn⟩)
  · obtain ⟨k, hkU⟩ := iInf_lt_iff.mp hU
    rcases eq_or_ne U ⊤ with rfl | hUtop
    · exact Eventually.of_forall fun N ↦ EReal.coe_lt_top _
    · rcases eq_or_ne U ⊥ with rfl | hUbot
      · exact (not_lt_bot hkU).elim
      · lift U to ℝ using ⟨hUtop, hUbot⟩
        have hk_lt : a k / (k.val : ℝ) < U := EReal.coe_lt_coe_iff.mp hkU
        exact (ha.eventually_div_lt_of_div_lt k.property hk_lt).mono
          fun N hN ↦ EReal.coe_lt_coe_iff.mpr hN

end Convergence

/-! ### 4. Non-vacuity and sharp separation witnesses -/

section Witnesses

/-- Separation witness distinguishing `Subadditive.IsDeBruijnErdosSubadditive` from
`Subadditive.PosSubadditive`: $a(1) = a(2) = 0$, $a(3) = -2$, $a(4) = -1$, and $a(n) = -n$ for
$n \ge 5$ (with $a(0) = 0$). -/
@[expose] def deBruijnErdosSepSeq (n : ℕ) : ℝ :=
  if n = 1 ∨ n = 2 then 0 else if n = 3 then -2 else if n = 4 then -1 else -(n : ℝ)

/-- Definitional equality expanding `Subadditive.deBruijnErdosSepSeq n`. -/
theorem deBruijnErdosSepSeq_def (n : ℕ) :
    deBruijnErdosSepSeq n =
      if n = 1 ∨ n = 2 then 0 else if n = 3 then -2 else if n = 4 then -1 else -(n : ℝ) := rfl

/-- Evaluating `Subadditive.deBruijnErdosSepSeq` at $0$. -/
@[simp, grind =] theorem deBruijnErdosSepSeq_zero :
    deBruijnErdosSepSeq 0 = 0 := by simp [deBruijnErdosSepSeq]

/-- Evaluating `Subadditive.deBruijnErdosSepSeq` at $1$. -/
@[simp, grind =] theorem deBruijnErdosSepSeq_one :
    deBruijnErdosSepSeq 1 = 0 := by simp [deBruijnErdosSepSeq]

/-- Evaluating `Subadditive.deBruijnErdosSepSeq` at $2$. -/
@[simp, grind =] theorem deBruijnErdosSepSeq_two :
    deBruijnErdosSepSeq 2 = 0 := by simp [deBruijnErdosSepSeq]

/-- Evaluating `Subadditive.deBruijnErdosSepSeq` at $3$. -/
@[simp, grind =] theorem deBruijnErdosSepSeq_three :
    deBruijnErdosSepSeq 3 = -2 := by simp [deBruijnErdosSepSeq]

/-- Evaluating `Subadditive.deBruijnErdosSepSeq` at $4$. -/
@[simp, grind =] theorem deBruijnErdosSepSeq_four :
    deBruijnErdosSepSeq 4 = -1 := by simp [deBruijnErdosSepSeq]

/-- Evaluating `Subadditive.deBruijnErdosSepSeq` at $n \ge 5$. -/
@[simp] theorem deBruijnErdosSepSeq_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    deBruijnErdosSepSeq n = -(n : ℝ) := by
  simp [deBruijnErdosSepSeq, show n ≠ 1 by omega, show n ≠ 2 by omega,
    show n ≠ 3 by omega, show n ≠ 4 by omega]

private lemma neg_natCast_le_deBruijnErdosSepSeq (k : ℕ) : -(k : ℝ) ≤ deBruijnErdosSepSeq k := by
  rcases k with _ | _ | _ | _ | _ | k <;> norm_num

/-- The sequence `Subadditive.deBruijnErdosSepSeq` is de Bruijn–Erdős subadditive. -/
theorem isDeBruijnErdosSubadditive_deBruijnErdosSepSeq :
    IsDeBruijnErdosSubadditive deBruijnErdosSepSeq := by
  intro n m hn hm hnm hmn
  by_cases h5 : 5 ≤ n + m
  · calc deBruijnErdosSepSeq (n + m) = -((n + m : ℕ) : ℝ) := deBruijnErdosSepSeq_of_five_le h5
      _ = -(n : ℝ) + -(m : ℝ) := by push_cast; ring
      _ ≤ deBruijnErdosSepSeq n + deBruijnErdosSepSeq m :=
          add_le_add (neg_natCast_le_deBruijnErdosSepSeq n)
            (neg_natCast_le_deBruijnErdosSepSeq m)
  · rcases n with _ | _ | _ | _ | n <;> rcases m with _ | _ | _ | _ | m <;> first | omega | norm_num

/-- The sequence `Subadditive.deBruijnErdosSepSeq` is not positive-index subadditive, since
$a(1 + 3) = -1 > 0 + (-2) = a(1) + a(3)$. -/
theorem not_posSubadditive_deBruijnErdosSepSeq : ¬ PosSubadditive deBruijnErdosSepSeq := fun h ↦ by
  have h13 := posSubadditive_iff.mp h 1 3 le_rfl (by omega)
  rw [show (1 + 3 : ℕ) = 4 from rfl] at h13; norm_num at h13

/-- Strict separation witness: there exists a sequence $a : \mathbb{N} \to \mathbb{R}$ that is
de Bruijn–Erdős subadditive without being positive-index subadditive. -/
theorem exists_isDeBruijnErdosSubadditive_not_posSubadditive :
    ∃ a : ℕ → ℝ, IsDeBruijnErdosSubadditive a ∧ ¬ PosSubadditive a :=
  ⟨deBruijnErdosSepSeq, isDeBruijnErdosSubadditive_deBruijnErdosSepSeq,
    not_posSubadditive_deBruijnErdosSepSeq⟩

/-- Exact limit evaluation: `deBruijnErdosLim deBruijnErdosSepSeq = -1`. -/
theorem deBruijnErdosLim_deBruijnErdosSepSeq :
    deBruijnErdosLim deBruijnErdosSepSeq = -1 := by
  have hlb : (-1 : ℝ) ∈
      lowerBounds ((fun n : ℕ ↦ deBruijnErdosSepSeq n / (n : ℝ)) '' Set.Ici 1) := by
    rintro _ ⟨n, hn, rfl⟩
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn)]; linarith [neg_natCast_le_deBruijnErdosSepSeq n]
  have h5 : (-1 : ℝ) ∈ (fun n : ℕ ↦ deBruijnErdosSepSeq n / (n : ℝ)) '' Set.Ici 1 :=
    ⟨5, Set.mem_Ici.mpr (by omega), by norm_num⟩
  exact le_antisymm (csInf_le ⟨-1, hlb⟩ h5) (le_csInf ⟨-1, h5⟩ hlb)

/-- Negative concrete witness: $n \mapsto n^2$ is not de Bruijn–Erdős subadditive, since
$(1 + 1)^2 = 4 > 1^2 + 1^2$. -/
theorem not_isDeBruijnErdosSubadditive_sq :
    ¬ IsDeBruijnErdosSubadditive (fun n : ℕ ↦ (n : ℝ) ^ 2) := fun h ↦ by
  have h1 := h 1 1 le_rfl le_rfl (by omega) (by omega); norm_num at h1

/-- Non-tautology witness: there exists a sequence $a : \mathbb{N} \to \mathbb{R}$ failing
`Subadditive.IsDeBruijnErdosSubadditive`. -/
theorem exists_not_isDeBruijnErdosSubadditive : ∃ a : ℕ → ℝ, ¬ IsDeBruijnErdosSubadditive a :=
  ⟨fun n ↦ (n : ℝ) ^ 2, not_isDeBruijnErdosSubadditive_sq⟩

end Witnesses

end Subadditive
