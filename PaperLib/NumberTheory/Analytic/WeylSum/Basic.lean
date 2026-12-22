module

public import Mathlib.Algebra.Group.ForwardDiff
public import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum

/-!
# Waring Counts, Weyl Sums, and Farey Circle-Method Decomposition

This module defines truncated and unrestricted Waring representation counts, degree-$k$ Weyl
exponential sums, complete modular sums, continuous Weyl oscillatory integrals, and iterated
forward difference operators for integer phases, and establishes truncation stabilization alongside
the circle-orthogonality and Farey major/minor arc integral decomposition.

## Main declarations

- `CircleMethod.waringRepCountTrunc`, `CircleMethod.waringRepCount`: truncated and unrestricted
  Waring representation counts $R_{s,k}(N; P)$ and $R_{s,k}(N)$.
- `CircleMethod.finite_waringRepSet`, `CircleMethod.waringRepCount_eq_trunc`: finiteness of
  positive-integer representations for $k \ge 1$ and stabilization $R_{s,k}(N) = R_{s,k}(N; P)$
  for $N < P^k$.
- `CircleMethod.waringRepCount_two_two_two`, `CircleMethod.waringRepCount_two_two_three`:
  non-vacuity witnesses for two squares.
- `CircleMethod.weylSum`, `CircleMethod.completeModSum`, `CircleMethod.weylOscIntegral`:
  degree-$k$ Weyl sum $f_k(\alpha; P)$, complete modular sum $S_k(q, a)$, and continuous
  oscillatory integral $v_k(\beta; P)$.
- `CircleMethod.iterFwdDiff`, `CircleMethod.phaseExpSum`, `CircleMethod.shiftedInter`:
  iterated forward-difference operator (built on Mathlib's `fwdDiff`), general phase sums
  $T(\Phi; J)$, and shifted intersections $J(h_1, \dots, h_j)$.
- `CircleMethod.waringRepCountTrunc_eq_farey_decomp`: Farey major/minor arc integral
  decomposition for $R_{s,k}(N; P)$ when $K > 2Q$.
-/

public section

namespace CircleMethod

/-! ### Waring representation counts, Weyl sums, and forward differences -/

/-- Truncated Waring representation count
$R_{s,k}(N; P) = \#\{(x_1, \dots, x_s) \in \{1, \dots, P\}^s : \sum_{i=1}^s x_i^k = N\}$. -/
def waringRepCountTrunc (s k N P : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 P).filter fun x ↦ ∑ i, x i ^ k = N).card

/-- Definitional equality for `CircleMethod.waringRepCountTrunc`. -/
theorem waringRepCountTrunc_def (s k N P : ℕ) :
    waringRepCountTrunc s k N P =
      ((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 P).filter fun x ↦ ∑ i, x i ^ k = N).card := by
  rfl

/-- At box bound $P = 0$, `CircleMethod.waringRepCountTrunc` equals $1$ when $s = N = 0$ and $0$
otherwise. -/
@[simp, grind =] theorem waringRepCountTrunc_zero_bound (s k N : ℕ) :
    waringRepCountTrunc s k N 0 = if s = 0 ∧ N = 0 then 1 else 0 := by
  rw [waringRepCountTrunc_def]
  by_cases hs : s = 0
  · subst hs
    have hpi : (Fintype.piFinset fun _ : Fin 0 ↦ Finset.Icc 1 0) = Finset.univ := by ext x; simp
    rw [hpi]
    by_cases hN : N = 0 <;> simp [hN, Eq.comm]
  · have hemp : ((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 0).filter
        fun x ↦ ∑ i, x i ^ k = N) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Finset.notMem_empty,
        iff_false, not_and]
      exact fun hx ↦ False.elim (by have h := hx ⟨0, Nat.pos_of_ne_zero hs⟩; omega)
    rw [hemp]; simp [hs]

/-- When $s \ge 1$ and the box bound is $P = 0$, the truncated Waring count vanishes. -/
theorem waringRepCountTrunc_zero_P_of_pos {s : ℕ} (hs : 1 ≤ s) (k N : ℕ) :
    waringRepCountTrunc s k N 0 = 0 := by simp [Nat.ne_zero_of_lt hs]

/-- Unrestricted Waring representation count
$R_{s,k}(N) = \#\{(x_1, \dots, x_s) \in \mathbb{Z}_{\ge 1}^s : \sum_{i=1}^s x_i^k = N\}$. -/
noncomputable def waringRepCount (s k N : ℕ) : ℕ :=
  Set.ncard {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i, x i ^ k = N}

/-- Definitional equality for `CircleMethod.waringRepCount`. -/
theorem waringRepCount_def (s k N : ℕ) :
    waringRepCount s k N = Set.ncard {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i, x i ^ k = N} := by rfl

/-- At target $N = 0$, `CircleMethod.waringRepCount` equals $1$ when $s = 0$ and $0$ otherwise. -/
@[simp, grind =] theorem waringRepCount_zero_target (s k : ℕ) :
    waringRepCount s k 0 = if s = 0 then 1 else 0 := by
  rw [waringRepCount_def]
  by_cases hs : s = 0
  · subst hs
    have huniv : {x : Fin 0 → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i, x i ^ k = 0} = Set.univ := by ext x; simp
    rw [huniv, Set.ncard_univ]; simp
  · let i₀ : Fin s := ⟨0, Nat.pos_of_ne_zero hs⟩
    have hemp : {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i, x i ^ k = 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and]; intro hx hsum
      have h1 : 1 ≤ x i₀ ^ k := one_le_pow₀ (hx i₀)
      have hle := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (x i ^ k)) (Finset.mem_univ i₀)
      omega
    rw [hemp]; simp [hs]

/-- For $k \ge 1$, the set of unrestricted positive-integer $k$-th power representations of $N$ in
$s$ variables is finite, ensuring `Set.ncard` evaluates true cardinality. -/
theorem finite_waringRepSet {s k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i, x i ^ k = N}.Finite := by
  refine ((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 N).finite_toSet).subset fun x hx ↦ ?_
  rw [Set.mem_ofPred] at hx; simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  refine fun i ↦ ⟨hx.1 i, ?_⟩
  have hpow : x i ≤ x i ^ k := Nat.le_self_pow (Nat.ne_zero_of_lt hk) (x i)
  have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (x j ^ k)) (Finset.mem_univ i)
  omega

/-- Truncation stabilization: whenever $N < P^k$, every positive-integer Waring representation of
$N$ has coordinates in $\{1, \dots, P\}$, so $R_{s,k}(N) = R_{s,k}(N; P)$. -/
theorem waringRepCount_eq_trunc {s k N P : ℕ} (hNP : N < P ^ k) :
    waringRepCount s k N = waringRepCountTrunc s k N P := by
  have hset : {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i, x i ^ k = N} =
      (((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 P).filter
        fun x ↦ ∑ i, x i ^ k = N) : Set (Fin s → ℕ)) := by
    ext x
    simp only [Set.mem_ofPred, Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun ⟨hx1, hsum⟩ ↦ ⟨fun i ↦ ⟨hx1 i, ?_⟩, hsum⟩,
      fun ⟨hx, hsum⟩ ↦ ⟨fun i ↦ (hx i).1, hsum⟩⟩
    have hle : x i ^ k ≤ N := by
      rw [← hsum]; exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (x j ^ k)) (Finset.mem_univ i)
    have hlt : x i ^ k < P ^ k := lt_of_le_of_lt hle hNP
    by_contra! hgt
    exact absurd (Nat.pow_le_pow_left hgt.le k) (not_le_of_gt hlt)
  rw [waringRepCount_def, hset, Set.ncard_coe_finset, waringRepCountTrunc_def]

/-- Non-vacuity witness: $2 = 1^2 + 1^2$ has a unique representation as a sum of two positive
squares. -/
theorem waringRepCount_two_two_two : waringRepCount 2 2 2 = 1 := by
  rw [waringRepCount_eq_trunc (P := 2) (by norm_num), waringRepCountTrunc_def]; decide

/-- Non-vacuity witness: $3$ has zero representations as a sum of two positive squares. -/
theorem waringRepCount_two_two_three : waringRepCount 2 2 3 = 0 := by
  rw [waringRepCount_eq_trunc (P := 2) (by norm_num), waringRepCountTrunc_def]; decide

/-- Degree-$k$ Weyl exponential sum $f_k(\alpha; P) = \sum_{m=1}^{P} e(\alpha m^k)$. -/
noncomputable def weylSum (k P : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 P, stdExp (α * (m : ℝ) ^ k)

/-- Definitional equality for `CircleMethod.weylSum`. -/
theorem weylSum_def (k P : ℕ) (α : ℝ) :
    weylSum k P α = ∑ m ∈ Finset.Icc 1 P, stdExp (α * (m : ℝ) ^ k) := by rfl

/-- At bound $P = 0$, the Weyl sum `CircleMethod.weylSum` vanishes. -/
@[simp, grind =]
theorem weylSum_zero_bound (k : ℕ) (α : ℝ) : weylSum k 0 α = 0 := by simp [weylSum_def]

/-- At frequency $\alpha = 0$, the Weyl sum `CircleMethod.weylSum k P 0` equals $P$. -/
@[simp, grind =] theorem weylSum_zero_freq (k P : ℕ) : weylSum k P 0 = P := by simp [weylSum_def]

/-- The degree-$k$ Weyl sum `CircleMethod.weylSum k P` is $1$-periodic. -/
theorem weylSum_periodic (k P : ℕ) : Function.Periodic (weylSum k P) 1 := fun α ↦ by
  simp only [weylSum_def]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show (α + 1) * (m : ℝ) ^ k = α * (m : ℝ) ^ k + (((m ^ k : ℕ) : ℤ) : ℝ) by push_cast; ring,
    stdExp_add_intCast]

/-- Continuity of the degree-$k$ Weyl sum `CircleMethod.weylSum k P`. -/
@[fun_prop]
theorem continuous_weylSum (k P : ℕ) : Continuous (weylSum k P) := by
  rw [show weylSum k P = fun α ↦ ∑ m ∈ Finset.Icc 1 P, stdExp (α * (m : ℝ) ^ k) from
    funext (weylSum_def k P)]
  fun_prop

/-- Trivial triangle-inequality bound $|f_k(\alpha; P)| \le P$. -/
theorem norm_weylSum_le (k P : ℕ) (α : ℝ) : ‖weylSum k P α‖ ≤ P := by
  rw [weylSum_def]; exact (norm_sum_le _ _).trans (by simp)

/-- Complete modular exponential sum $S_k(q, a) = \sum_{r=1}^{q} e(a r^k / q)$. -/
noncomputable def completeModSum (k q : ℕ) (a : ℤ) : ℂ :=
  ∑ r ∈ Finset.Icc 1 q, stdExp ((a : ℝ) * (r : ℝ) ^ k / q)

/-- Definitional equality for `CircleMethod.completeModSum`. -/
theorem completeModSum_def (k q : ℕ) (a : ℤ) :
    completeModSum k q a = ∑ r ∈ Finset.Icc 1 q, stdExp ((a : ℝ) * (r : ℝ) ^ k / q) := by rfl

/-- At modulus $q = 0$, the complete modular sum `CircleMethod.completeModSum` vanishes. -/
@[simp, grind =] theorem completeModSum_zero_mod (k : ℕ) (a : ℤ) : completeModSum k 0 a = 0 := by
  simp [completeModSum_def]

/-- At numerator $a = 0$, `CircleMethod.completeModSum k q 0` equals $q$. -/
@[simp, grind =] theorem completeModSum_zero_num (k q : ℕ) : completeModSum k q 0 = q := by
  simp [completeModSum_def]

/-- Trivial triangle-inequality bound $|S_k(q, a)| \le q$. -/
theorem norm_completeModSum_le (k q : ℕ) (a : ℤ) : ‖completeModSum k q a‖ ≤ q := by
  rw [completeModSum_def]; exact (norm_sum_le _ _).trans (by simp)

/-- Continuous Weyl oscillatory integral $v_k(\beta; P) = \int_0^P e(\beta \gamma^k)\, d\gamma$. -/
noncomputable def weylOscIntegral (k P : ℕ) (β : ℝ) : ℂ :=
  ∫ γ in (0 : ℝ)..P, stdExp (β * γ ^ k)

/-- Definitional equality for `CircleMethod.weylOscIntegral`. -/
theorem weylOscIntegral_def (k P : ℕ) (β : ℝ) :
    weylOscIntegral k P β = ∫ γ in (0 : ℝ)..P, stdExp (β * γ ^ k) := by rfl

/-- At upper limit $P = 0$, `CircleMethod.weylOscIntegral` vanishes. -/
@[simp, grind =]
theorem weylOscIntegral_zero_bound (k : ℕ) (β : ℝ) : weylOscIntegral k 0 β = 0 := by
  simp [weylOscIntegral_def]

/-- At frequency $\beta = 0$, `CircleMethod.weylOscIntegral k P 0` equals $P$. -/
@[simp, grind =] theorem weylOscIntegral_zero_freq (k P : ℕ) : weylOscIntegral k P 0 = P := by
  simp [weylOscIntegral_def]

/-- Iterated forward difference $\Delta_{h_j} \cdots \Delta_{h_1} \Phi$ along a tuple of integer
shifts $h : \mathrm{Fin}\ j \to \mathbb{Z}$. -/
def iterFwdDiff : ∀ {j : ℕ}, (Fin j → ℤ) → (ℤ → ℝ) → ℤ → ℝ
  | 0, _, Φ => Φ
  | _ + 1, h, Φ => iterFwdDiff (Fin.tail h) (fwdDiff (h 0) Φ)

/-- Zero-fold iterated forward difference leaves $\Phi$ unchanged. -/
@[simp, grind =]
theorem iterFwdDiff_zero (h : Fin 0 → ℤ) (Φ : ℤ → ℝ) : iterFwdDiff h Φ = Φ := by rfl

/-- Recursive step peeling off the leading shift $h_0$ in `CircleMethod.iterFwdDiff`. -/
@[simp, grind =] theorem iterFwdDiff_succ {j : ℕ} (h : Fin (j + 1) → ℤ) (Φ : ℤ → ℝ) :
    iterFwdDiff h Φ = iterFwdDiff (Fin.tail h) (fwdDiff (h 0) Φ) := by rfl

/-- Exponential sum $T(\Phi; J) = \sum_{m \in J} e(\Phi(m))$ of an integer phase
$\Phi : \mathbb{Z} \to \mathbb{R}$ over a finite subset $J \subseteq \mathbb{Z}$. -/
noncomputable def phaseExpSum (Φ : ℤ → ℝ) (J : Finset ℤ) : ℂ := ∑ m ∈ J, stdExp (Φ m)

/-- Definitional equality for `CircleMethod.phaseExpSum`. -/
theorem phaseExpSum_def (Φ : ℤ → ℝ) (J : Finset ℤ) :
    phaseExpSum Φ J = ∑ m ∈ J, stdExp (Φ m) := by rfl

/-- Over the empty index set, `CircleMethod.phaseExpSum` vanishes. -/
@[simp, grind =]
theorem phaseExpSum_empty (Φ : ℤ → ℝ) : phaseExpSum Φ ∅ = 0 := by simp [phaseExpSum_def]

/-- Shifted cube intersection
$J(h_1, \dots, h_j) = \{m \in \mathbb{Z} : \forall \varepsilon \in \{0, 1\}^j,\,
m + \sum_{r=1}^j \varepsilon_r h_r \in J\}$. -/
def shiftedInter {j : ℕ} (J : Finset ℤ) (h : Fin j → ℤ) : Finset ℤ :=
  J.filter fun m ↦ ∀ ε : Fin j → Bool, m + (∑ r : Fin j, if ε r then h r else 0) ∈ J

/-- Definitional equality for `CircleMethod.shiftedInter`. -/
theorem shiftedInter_def {j : ℕ} (J : Finset ℤ) (h : Fin j → ℤ) :
    shiftedInter J h =
      J.filter fun m ↦ ∀ ε : Fin j → Bool, m + (∑ r : Fin j, if ε r then h r else 0) ∈ J := by rfl

/-- Membership characterization for the shifted cube intersection `CircleMethod.shiftedInter`. -/
@[simp, grind =] theorem mem_shiftedInter_iff {j : ℕ} {J : Finset ℤ} {h : Fin j → ℤ} {m : ℤ} :
    m ∈ shiftedInter J h ↔
      ∀ ε : Fin j → Bool, m + (∑ r : Fin j, if ε r then h r else 0) ∈ J := by
  rw [shiftedInter_def, Finset.mem_filter]
  exact ⟨fun hm ↦ hm.2, fun hall ↦ ⟨by simpa using hall (fun _ ↦ false), hall⟩⟩

/-! ### Circle orthogonality and Farey major/minor arc decomposition -/

private lemma prod_stdExp {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ s, stdExp (f i) = stdExp (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, stdExp_add]

private lemma integral_zero_one_stdExp_int (m : ℤ) :
    ∫ α in (0 : ℝ)..1, stdExp (α * m) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc_ne : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hm)
    set F : ℝ → ℂ := fun α ↦ stdExp (α * m) / c
    have hF_cont : ContinuousOn F (Set.Icc 0 1) := by dsimp [F]; fun_prop
    have hF_deriv : ∀ α ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (stdExp (α * m)) α := fun α _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ t * (m : ℝ)) (1 * (m : ℝ)) α :=
        (hasDerivAt_id α).mul_const (m : ℝ)
      have hdiv := ((hasDerivAt_stdExp (α * m)).scomp α hlin).div_const c
      have hd_eq : ((1 * (m : ℝ)) • (2 * Real.pi * Complex.I * stdExp (α * m))) / c =
          stdExp (α * m) := by rw [Complex.real_smul]; dsimp [c]; push_cast; field_simp [hc_ne]
      simpa only [Function.comp_def, hd_eq] using hdiv
    have hint : IntervalIntegrable (fun α : ℝ ↦ stdExp (α * m)) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous fun α : ℝ ↦ stdExp (α * m)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv hint]
    dsimp [F]; simp [one_mul, zero_mul]

private lemma waringRepCountTrunc_eq_integral_zero_one (s k N P : ℕ) :
    (waringRepCountTrunc s k N P : ℂ) =
      ∫ α in (0 : ℝ)..1, weylSum k P α ^ s * stdExp (-(α * N)) := by
  set B : Finset (Fin s → ℕ) := Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 P
  have hexpand : ∀ α : ℝ, weylSum k P α ^ s * stdExp (-(α * N)) =
      ∑ x ∈ B, stdExp (α * ((((∑ i : Fin s, x i ^ k : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ)) := fun α ↦ by
    have hpow : weylSum k P α ^ s =
        ∏ _i : Fin s, ∑ m ∈ Finset.Icc 1 P, stdExp (α * (m : ℝ) ^ k) := by
      rw [weylSum_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow, Finset.prod_univ_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [prod_stdExp, ← stdExp_add, ← Finset.mul_sum]; congr 1; push_cast; ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum fun x _ ↦ (by fun_prop : Continuous fun α : ℝ ↦
    stdExp (α * ((((∑ i : Fin s, x i ^ k : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ))).intervalIntegrable 0 1]
  simp_rw [integral_zero_one_stdExp_int]
  have hsum : (∑ x ∈ B, if (((∑ i : Fin s, x i ^ k : ℕ) : ℤ) - (N : ℤ)) = 0 then (1 : ℂ) else 0) =
      ∑ x ∈ B with ∑ i : Fin s, x i ^ k = N, (1 : ℂ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext x; simp only [Finset.mem_filter, sub_eq_zero]; exact
      ⟨fun ⟨hx, h⟩ ↦ ⟨hx, Int.ofNat.inj h⟩, fun ⟨hx, h⟩ ↦ ⟨hx, congrArg Nat.cast h⟩⟩)
      fun _ _ ↦ rfl
  rw [hsum, Finset.sum_const, nsmul_one, waringRepCountTrunc_def]

private lemma setIntegral_majorArc_eq {q a : ℕ} {K : ℝ} {g : ℝ → ℂ}
    (hq1 : 1 ≤ q) (ha : a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q))
    (hK2 : 2 < K) (hg_cont : Continuous g) (hg_per : Function.Periodic g 1) :
    ∫ α in majorArc q a K, g α =
      ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)), g ((a : ℝ) / q + β) := by
  rw [Finset.mem_filter, Finset.mem_Icc] at ha; rcases ha with ⟨⟨ha1, haq⟩, hcop⟩
  by_cases hq_eq : q = 1
  · subst hq_eq
    obtain rfl : a = 1 := le_antisymm haq ha1; have hK_pos : 0 < K := by linarith
    have h1K_pos : 0 < 1 / K := one_div_pos.mpr hK_pos
    have h1K_lt : 1 / K < 1 - 1 / K := by linarith [(one_div_lt_one_div hK_pos two_pos).mpr hK2]
    have hdisj : Disjoint (Set.Icc 0 (1 / K)) (Set.Ico (1 - 1 / K) 1) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by linarith [h₁.2, h₂.1]
    rw [majorArc_one_one_eq_union hK2, MeasureTheory.setIntegral_union hdisj measurableSet_Ico
      hg_cont.continuousOn.integrableOn_Icc
      (hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)]
    have hI₁ : ∫ α in Set.Icc 0 (1 / K), g α = ∫ β in (0 : ℝ)..(1 / K), g (1 + β) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1K_pos.le]
      exact intervalIntegral.integral_congr fun β _ ↦ by simpa [add_comm] using (hg_per β).symm
    have hI₂ : ∫ α in Set.Ico (1 - 1 / K) 1, g α = ∫ β in (-(1 / K))..0, g (1 + β) := by
      rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : 1 - 1 / K ≤ 1),
        intervalIntegral.integral_comp_add_left g 1 (a := -(1 / K)) (b := 0)]
      simp [sub_eq_add_neg]
    rw [hI₁, hI₂, add_comm]; simp only [Nat.cast_one, div_one, one_mul]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hg_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
      ((hg_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
  · have hq2 : 2 ≤ q := by omega
    have ha_lt : a < q := lt_of_le_of_ne haq (by rintro rfl; rw [Nat.coprime_self] at hcop; omega)
    have hrad_nn : 0 ≤ 1 / ((q : ℝ) * K) := by positivity
    rw [majorArc_eq_Icc hq2 ha1 ha_lt hK2.le, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_left g ((a : ℝ) / q)
        (a := -(1 / ((q : ℝ) * K))) (b := 1 / ((q : ℝ) * K)), sub_eq_add_neg]

/-- Farey major/minor arc integral formula for the truncated Waring representation count
$R_{s,k}(N; P)$ whenever $K > 2Q$. -/
theorem waringRepCountTrunc_eq_farey_decomp {s k N P Q : ℕ} {K : ℝ} (hK : 2 * (Q : ℝ) < K) :
    (waringRepCountTrunc s k N P : ℂ) =
      (∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
            weylSum k P ((a : ℝ) / q + β) ^ s * stdExp (-(((a : ℝ) / q + β) * N))) +
      ∫ α in minorArcs Q K, weylSum k P α ^ s * stdExp (-(α * N)) := by
  set g : ℝ → ℂ := fun α ↦ weylSum k P α ^ s * stdExp (-(α * N))
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_per : Function.Periodic g 1 := fun α ↦ by
    dsimp [g]
    rw [weylSum_periodic k P α,
      show -((α + 1) * (N : ℝ)) = -(α * (N : ℝ)) - ((N : ℤ) : ℝ) by push_cast; ring,
      stdExp_sub_intCast]
  have hint_Ico : MeasureTheory.IntegrableOn g (Set.Ico 0 1) :=
    hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  rw [waringRepCountTrunc_eq_integral_zero_one, intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_Ico_eq_integral_Ioc, ← majorArcUnion_union_minorArcs Q K,
    MeasureTheory.setIntegral_union (disjoint_majorArcUnion_minorArcs Q K)
      (measurableSet_minorArcs Q K)
      (hint_Ico.mono_set (majorArcUnion_subset_Ico Q K))
      (hint_Ico.mono_set (minorArcs_subset_Ico Q K))]
  congr 1
  set idx : Finset (Σ _q : ℕ, ℕ) :=
    (Finset.Icc 1 Q).sigma fun q ↦ (Finset.Icc 1 q).filter (Nat.Coprime · q)
  have hunion_eq : majorArcUnion Q K = ⋃ p ∈ idx, majorArc p.1 p.2 K := by
    ext α
    rw [mem_majorArcUnion_iff]
    simp only [idx, Set.mem_iUnion, Finset.mem_sigma, Finset.mem_filter, Sigma.exists]
    exact ⟨fun ⟨q, hq, a, ha, hcop, hα⟩ ↦ ⟨q, a, ⟨hq, ha, hcop⟩, hα⟩,
      fun ⟨q, a, ⟨hq, ha, hcop⟩, hα⟩ ↦ ⟨q, hq, a, ha, hcop, hα⟩⟩
  have hdisj : Set.Pairwise (idx : Set (Σ _q : ℕ, ℕ))
      (Function.onFun Disjoint fun p ↦ majorArc p.1 p.2 K) := by
    intro p₁ hp₁ p₂ hp₂ hne
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, idx] at hp₁ hp₂
    exact disjoint_majorArc hp₁.1 hp₂.1 hp₁.2.1 hp₂.2.1 hp₁.2.2 hp₂.2.2 hK fun hprod ↦
      hne (Sigma.ext (Prod.mk.inj hprod).1 (heq_of_eq (Prod.mk.inj hprod).2))
  rw [hunion_eq, MeasureTheory.integral_biUnion_finset idx
      (fun p _ ↦ measurableSet_majorArc p.1 p.2 K) hdisj
      (fun p _ ↦ hint_Ico.mono_set (majorArc_subset_Ico p.1 p.2 K)), Finset.sum_sigma]
  refine Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_Icc] at hq; have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hq.1.trans hq.2
  exact setIntegral_majorArc_eq hq.1 ha (by linarith) hg_cont hg_per

end CircleMethod
