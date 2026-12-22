module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.AlmostPrime.Basic

/-!
# Simultaneous $E_2(C)$-Values of Admissible Linear Forms

Registers the canonical Goldston–Graham–Pintz–Yıldırım simultaneous squarefree-semiprime pillar for
admissible triples of linear forms (`Nat.exists_infinite_pair_e2Set_of_admissible_triple`), proves
under standard Lean axioms unconditional base-case witnesses, joint non-vacuity on $(n + 1, n + 3, n
+ 7)$, and
hypothesis-sharpness negations, and deduces `@[megatheorem_corollary]` consequences for arbitrary
integer intercepts, general arity $g \ge 3$, bounded gaps $\le 6$ between $E_2(C)$-numbers, and
simultaneous exact $E_2(C)$-quotients $(a_i x + b_i) / r_i$.

## Main declarations

- **Base cases (under standard Lean axioms), non-vacuity, and sharpness**:
  - `Nat.infinite_e2Set`: $E_2(C)$ is infinite for every $C \in \mathbb{N}$.
  - `Nat.linearFormDiscriminant_one_three_seven_ne_zero`,
    `Nat.isAdmissibleLinearFormTuple_one_three_seven`: joint non-vacuity of all hypotheses of the
    canonical pillar on the triple $(n + 1, n + 3, n + 7)$.
  - `Nat.not_forall_exists_infinite_pair_e2Set_without_admissible`: refutation of the universal
    three-form statement when `Int.IsAdmissibleLinearFormTuple` is omitted.
- **Canonical megatheorem pillar**:
  - `Nat.exists_infinite_pair_e2Set_of_admissible_triple` (Goldston–Graham–Pintz–Yıldırım 2009,
    Proc. Lond. Math. Soc. (3) 98, 741–774, Theorem 3; Goldston–Graham–Pintz–Yıldırım 2011, IMRN,
    no. 7, 1439–1450, Theorem 2.1).
- **`@[megatheorem_corollary]` consequences**:
  - `Int.exists_infinite_pair_e2Set_of_admissible_triple`: admissible triples with arbitrary
    integer intercepts $b : \mathrm{Fin}\,3 \to \mathbb{Z}$.
  - `Nat.exists_infinite_pair_e2Set_of_admissible`: admissible tuples of $g \ge 3$ linear forms.
  - `Nat.infinite_e2Set_bounded_gap_six`: infinitely many pairs in $E_2(C)$ with gap at most $6$
    (Goldston–Graham–Pintz–Yıldırım 2009, Theorem 1).
  - `Nat.exists_infinite_pair_isExactE2Quotient_of_coprime`: simultaneous exact $E_2(C)$-quotients
    under pairwise coprime moduli (Goldston–Graham–Pintz–Yıldırım 2011, IMRN, Corollary 2.1).
  - `Nat.exists_infinite_pair_linear_succ_isExactE2Quotient`,
    `Nat.exists_infinite_pair_dvd_and_div_mem_e2Set`: simultaneous exact $E_2(C)$-quotients for
    unit-intercept forms $(a_i x + 1) / r_i$ without slope-distinctness assumptions (Eberhard 2026,
    Theorem 1).

## References

* Sean Eberhard, *Ratios of consecutive values of the divisor function*, arXiv:2505.00727 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1 — Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness
  counterexamples -/

namespace Nat

/-- For every threshold $C \in \mathbb{N}$, the set `Nat.e2Set C` of squarefree semiprimes with
prime factors exceeding $C$ is infinite. -/
theorem infinite_e2Set (C : ℕ) : (e2Set C).Infinite := by
  have hinf := infinite_linear_mem_e2Set_of_coprime Nat.one_pos (Nat.coprime_one_left 0) C
  refine hinf.mono ?_
  rintro x ⟨-, hx⟩
  simpa using hx

/-- The classic triple $(n + 1, n + 3, n + 7)$ with $a = (1, 1, 1)$ and $b = (1, 3, 7)$ has nonzero
linear-form discriminant $E(a, b) \ne 0$. -/
theorem linearFormDiscriminant_one_three_seven_ne_zero :
    Int.linearFormDiscriminant 3
      (fun i ↦ ((![1, 1, 1] i : ℕ) : ℤ))
      (fun i ↦ ((![1, 3, 7] i : ℕ) : ℤ)) ≠ 0 := by
  refine Int.linearFormDiscriminant_ne_zero_iff.mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> decide
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- The classic triple $(n + 1, n + 3, n + 7)$ with $a = (1, 1, 1)$ and $b = (1, 3, 7)$ is an
admissible linear-form tuple across all primes. -/
theorem isAdmissibleLinearFormTuple_one_three_seven :
    Int.IsAdmissibleLinearFormTuple 3
      (fun i ↦ ((![1, 1, 1] i : ℕ) : ℤ))
      (fun i ↦ ((![1, 3, 7] i : ℕ) : ℤ)) := by
  rw [Int.isAdmissibleLinearFormTuple_def]
  intro p hp
  by_cases hp3 : 3 < p
  · refine Int.linearFormSolutionCount_lt_of_prime_gt hp hp3 fun i ⟨hdvd, _⟩ ↦ ?_
    have hp1 : p ∣ 1 := by
      fin_cases i <;> exact Int.ofNat_dvd.mp hdvd
    exact hp.not_dvd_one hp1
  · have hp_cases : p = 2 ∨ p = 3 := by
      have hp2 := hp.two_le
      omega
    rcases hp_cases with rfl | rfl
    · refine Int.linearFormSolutionCount_lt_of_exists_not_dvd (n := 0) (by decide) ?_
      rw [Fin.prod_univ_three]
      decide
    · refine Int.linearFormSolutionCount_lt_of_exists_not_dvd (n := 1) (by decide) ?_
      rw [Fin.prod_univ_three]
      decide

/-- Dropping `Int.IsAdmissibleLinearFormTuple` falsifies the simultaneous $E_2(C)$-value conclusion
for positive-slope triples with nonzero discriminant. -/
theorem not_forall_exists_infinite_pair_e2Set_without_admissible :
    ¬ ∀ (a b : Fin 3 → ℕ), (∀ i, 0 < a i) →
      Int.linearFormDiscriminant 3 (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) ≠ 0 →
      ∀ C : ℕ, ∃ i j : Fin 3, i < j ∧
        {n : ℕ | 0 < n ∧ a i * n + b i ∈ Nat.e2Set C ∧ a j * n + b j ∈ Nat.e2Set C}.Infinite := by
  intro hall
  obtain ⟨ha, hdisc, -, hnone⟩ := even_triple_not_admissible_and_notMem_e2Set
  obtain ⟨i, j, -, hinf⟩ := hall ![2, 2, 2] ![2, 4, 6] ha hdisc 2
  obtain ⟨n, -, hmem, -⟩ := hinf.nonempty
  exact hnone n i hmem

/-! ### Section 2 — Canonical Goldston–Graham–Pintz–Yıldırım megatheorem pillar -/

/-- For any admissible triple of linear forms $L_i(n) = a_i n + b_i$ ($i \in \mathrm{Fin}\,3$) with
positive slopes $a_i > 0$, nonnegative integer intercepts $b_i \in \mathbb{N}$, and nonzero
discriminant $E(a, b) \ne 0$, and for every prime-factor threshold $C \in \mathbb{N}$, at least two
of the three forms simultaneously take squarefree-semiprime values in `Nat.e2Set C` for infinitely
many positive integers $n$. -/
megatheorem exists_infinite_pair_e2Set_of_admissible_triple
    (a b : Fin 3 → ℕ) (ha : ∀ i, 0 < a i)
    (hdisc : Int.linearFormDiscriminant 3 (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) ≠ 0)
    (hadm : Int.IsAdmissibleLinearFormTuple 3 (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)))
    (C : ℕ) :
    ∃ i j : Fin 3, i < j ∧
      {n : ℕ | 0 < n ∧ a i * n + b i ∈ Nat.e2Set C ∧ a j * n + b j ∈ Nat.e2Set C}.Infinite

end Nat

/-! ### Section 3 — `@[megatheorem_corollary]` consequences -/

namespace Int

/-- For any admissible triple of integer linear forms $L_i(n) = a_i n + b_i$ with positive slopes
$a_i > 0$, arbitrary integer intercepts $b_i \in \mathbb{Z}$, and nonzero discriminant
$E(a, b) \ne 0$, and for every $C \in \mathbb{N}$, there exist indices $i < j$ such that $L_i(n)$
and $L_j(n)$ simultaneously belong to the cast image of `Nat.e2Set C` in $\mathbb{Z}$ for
infinitely many $n > 0$. -/
@[megatheorem_corollary]
theorem exists_infinite_pair_e2Set_of_admissible_triple
    (a : Fin 3 → ℕ) (b : Fin 3 → ℤ) (ha : ∀ i, 0 < a i)
    (hdisc : Int.linearFormDiscriminant 3 (fun i ↦ (a i : ℤ)) b ≠ 0)
    (hadm : Int.IsAdmissibleLinearFormTuple 3 (fun i ↦ (a i : ℤ)) b)
    (C : ℕ) :
    ∃ i j : Fin 3, i < j ∧
      {n : ℕ | 0 < n ∧ (a i : ℤ) * n + b i ∈ ((↑) : ℕ → ℤ) '' Nat.e2Set C ∧
        (a j : ℤ) * n + b j ∈ ((↑) : ℕ → ℤ) '' Nat.e2Set C}.Infinite := by
  let N₀ : ℕ := Finset.univ.sup fun i : Fin 3 ↦ (b i).natAbs
  have hnonneg : ∀ i : Fin 3, 0 ≤ b i + (a i : ℤ) * (N₀ : ℤ) := fun i ↦ by
    have hsup : (b i).natAbs ≤ N₀ :=
      Finset.le_sup (f := fun j : Fin 3 ↦ (b j).natAbs) (Finset.mem_univ i)
    have hN : ((b i).natAbs : ℤ) ≤ (a i : ℤ) * (N₀ : ℤ) :=
      (Int.ofNat_le.mpr hsup).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg N₀) (by exact_mod_cast ha i))
    omega
  let b' : Fin 3 → ℕ := fun i ↦ (b i + (a i : ℤ) * (N₀ : ℤ)).toNat
  have hb'_cast : (fun i : Fin 3 ↦ (b' i : ℤ)) = fun i ↦ b i + (a i : ℤ) * (N₀ : ℤ) := by
    funext i
    exact Int.toNat_of_nonneg (hnonneg i)
  have hdisc' :
      Int.linearFormDiscriminant 3 (fun i ↦ (a i : ℤ)) (fun i ↦ (b' i : ℤ)) ≠ 0 := by
    rw [hb'_cast, Int.linearFormDiscriminant_add_mul]
    exact hdisc
  have hadm' :
      Int.IsAdmissibleLinearFormTuple 3 (fun i ↦ (a i : ℤ)) (fun i ↦ (b' i : ℤ)) := by
    rw [hb'_cast, Int.isAdmissibleLinearFormTuple_add_mul_iff]
    exact hadm
  obtain ⟨i, j, hij, hinf⟩ :=
    Nat.exists_infinite_pair_e2Set_of_admissible_triple a b' ha hdisc' hadm' C
  refine ⟨i, j, hij, ?_⟩
  refine (hinf.image (Set.injOn_of_injective (add_left_injective N₀))).mono ?_
  rintro _ ⟨m, ⟨hm_pos, hmi, hmj⟩, rfl⟩
  dsimp only
  have hval : ∀ k : Fin 3, (a k : ℤ) * (m + N₀ : ℕ) + b k = ((a k * m + b' k : ℕ) : ℤ) :=
    fun k ↦ by
      have hbk := congrFun hb'_cast k
      push_cast
      linarith
  exact ⟨Nat.add_pos_left hm_pos N₀,
    ⟨a i * m + b' i, hmi, (hval i).symm⟩, ⟨a j * m + b' j, hmj, (hval j).symm⟩⟩

end Int

namespace Nat

/-- For any $g \ge 3$ and any admissible $g$-tuple of linear forms $L_i(n) = a_i n + b_i$ with
$a_i > 0$ and nonzero discriminant $E(a, b) \ne 0$, and for every $C \in \mathbb{N}$, at least two
of the $g$ forms simultaneously belong to `Nat.e2Set C` for infinitely many $n > 0$. -/
@[megatheorem_corollary]
theorem exists_infinite_pair_e2Set_of_admissible
    {g : ℕ} (hg : 3 ≤ g) (a b : Fin g → ℕ) (ha : ∀ i, 0 < a i)
    (hdisc : Int.linearFormDiscriminant g (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)) ≠ 0)
    (hadm : Int.IsAdmissibleLinearFormTuple g (fun i ↦ (a i : ℤ)) (fun i ↦ (b i : ℤ)))
    (C : ℕ) :
    ∃ i j : Fin g, i < j ∧
      {n : ℕ | 0 < n ∧ a i * n + b i ∈ Nat.e2Set C ∧ a j * n + b j ∈ Nat.e2Set C}.Infinite := by
  let f : Fin 3 → Fin g := Fin.castLE hg
  have hf_mono : StrictMono f := fun x y hxy ↦ hxy
  have hdisc3 : Int.linearFormDiscriminant 3
      (fun k ↦ ((a (f k) : ℕ) : ℤ)) (fun k ↦ ((b (f k) : ℕ) : ℤ)) ≠ 0 :=
    Int.linearFormDiscriminant_comp_ne_zero hdisc hf_mono
  have hadm3 : Int.IsAdmissibleLinearFormTuple 3
      (fun k ↦ ((a (f k) : ℕ) : ℤ)) (fun k ↦ ((b (f k) : ℕ) : ℤ)) :=
    hadm.comp_injective hf_mono.injective
  obtain ⟨i, j, hij, hinf⟩ :=
    exists_infinite_pair_e2Set_of_admissible_triple (a ∘ f) (b ∘ f) (fun k ↦ ha (f k))
      hdisc3 hadm3 C
  exact ⟨f i, f j, hf_mono hij, hinf⟩

/-- Bounded gaps of size at most $6$ between squarefree semiprimes: for every $C \in \mathbb{N}$,
infinitely many $m \in E_2(C)$ admit an element $m' \in E_2(C)$ satisfying $m < m'$ and
$m' - m \le 6$. -/
@[megatheorem_corollary]
theorem infinite_e2Set_bounded_gap_six (C : ℕ) :
    {m : ℕ | m ∈ e2Set C ∧ ∃ m' ∈ e2Set C, m < m' ∧ m' - m ≤ 6}.Infinite := by
  let a : Fin 3 → ℕ := ![1, 1, 1]
  let b : Fin 3 → ℕ := ![1, 3, 7]
  have ha : ∀ i : Fin 3, 0 < a i := fun i ↦ by fin_cases i <;> decide
  obtain ⟨i, j, hij, hinf⟩ :=
    exists_infinite_pair_e2Set_of_admissible_triple a b ha
      linearFormDiscriminant_one_three_seven_ne_zero
      isAdmissibleLinearFormTuple_one_three_seven C
  have hb_gap : b i < b j ∧ b j - b i ≤ 6 := by
    fin_cases i <;> fin_cases j <;> simp [b] at hij ⊢
  have hai_eq : a i = 1 := by fin_cases i <;> rfl
  have haj_eq : a j = 1 := by fin_cases j <;> rfl
  refine (hinf.image (Set.injOn_of_injective (add_left_injective (b i)))).mono ?_
  rintro _ ⟨n, ⟨-, hmi, hmj⟩, rfl⟩
  dsimp only
  rw [hai_eq, one_mul] at hmi
  rw [haj_eq, one_mul] at hmj
  exact ⟨hmi, n + b j, hmj, by omega, by omega⟩

/-- Simultaneous exact $E_2(C)$-quotients under pairwise coprime moduli $r_0, r_1, r_2$: for
positive slopes $a_i > 0$, positive pairwise coprime moduli $r_i > 0$ satisfying $\gcd(r_i, a_i) =
1$ and $\gcd(r_i, |a_i b_j - a_j b_i|) = 1$, nonzero discriminant $E(a, b) \ne 0$, and local
admissibility outside prime divisors of $r_0 r_1 r_2$, at least two of the forms $a_i x + b_i$ have
simultaneous exact $E_2(C)$-quotients by $r_i$ for infinitely many $x > 0$. -/
@[megatheorem_corollary]
theorem exists_infinite_pair_isExactE2Quotient_of_coprime
    (a r : Fin 3 → ℕ) (b : Fin 3 → ℤ)
    (ha : ∀ i, 0 < a i) (hr : ∀ i, 0 < r i)
    (hcop_rr : Pairwise fun i j ↦ (r i).Coprime (r j))
    (hcop_ra : ∀ i, (r i).Coprime (a i))
    (hcop_det : ∀ i j, i ≠ j → (r i).Coprime ((a i : ℤ) * b j - (a j : ℤ) * b i).natAbs)
    (hdisc : Int.linearFormDiscriminant 3 (fun i ↦ (a i : ℤ)) b ≠ 0)
    (hadm_outside :
      ∀ p : ℕ, p.Prime → ¬ p ∣ ∏ i, r i →
        Int.linearFormSolutionCount 3 (fun i ↦ (a i : ℤ)) b p < p)
    (C : ℕ) :
    ∃ i j : Fin 3, i < j ∧
      {x : ℕ | 0 < x ∧
        (∃ m₁ : ℕ, (a i : ℤ) * x + b i = m₁ ∧ IsExactE2Quotient (r i) m₁ C) ∧
        (∃ m₂ : ℕ, (a j : ℤ) * x + b j = m₂ ∧ IsExactE2Quotient (r j) m₂ C)}.Infinite := by
  let R : ℕ := ∏ i, r i
  have hR_pos : 0 < R := Finset.prod_pos fun i _ ↦ hr i
  obtain ⟨x₀, A, B, hA, -, hfac, hdisc_AB, hadm_AB⟩ :=
    exists_crt_progression_admissible_triple a r b ha hr hcop_rr hcop_ra hcop_det hdisc
      hadm_outside
  obtain ⟨i, j, hij, hinf⟩ :=
    exists_infinite_pair_e2Set_of_admissible_triple A B hA hdisc_AB hadm_AB C
  have hinj : Function.Injective (fun y : ℕ ↦ x₀ + R * y) := fun y₁ y₂ heq ↦
    mul_left_cancel₀ hR_pos.ne' (add_left_cancel heq)
  refine ⟨i, j, hij, (hinf.image (Set.injOn_of_injective hinj)).mono ?_⟩
  rintro _ ⟨y, ⟨hy_pos, hyi, hyj⟩, rfl⟩
  have hpos_x : 0 < x₀ + R * y := by nlinarith
  refine ⟨hpos_x, ⟨r i * (A i * y + B i), ?_, ?_⟩, ⟨r j * (A j * y + B j), ?_, ?_⟩⟩
  · rw [hfac i y]; push_cast; rfl
  · exact isExactE2Quotient_iff_exists.mpr ⟨(hr i).ne', A i * y + B i, hyi, rfl⟩
  · rw [hfac j y]; push_cast; rfl
  · exact isExactE2Quotient_iff_exists.mpr ⟨(hr j).ne', A j * y + B j, hyj, rfl⟩

/-- Simultaneous exact $E_2(C)$-quotients for unit-intercept linear forms $(a_i x + 1) / r_i$
without assuming pairwise distinct slopes $a_0, a_1, a_2$. -/
@[megatheorem_corollary]
theorem exists_infinite_pair_linear_succ_isExactE2Quotient
    (a r : Fin 3 → ℕ) (ha : ∀ i, 0 < a i) (hr : ∀ i, 0 < r i)
    (hcop_ra : ∀ i, (r i).Coprime (a i))
    (hcop_diff : ∀ i j, i ≠ j → (r i).Coprime ((a i : ℤ) - (a j : ℤ)).natAbs)
    (hcop_rr : Pairwise fun i j ↦ (r i).Coprime (r j))
    (C : ℕ) :
    ∃ i j : Fin 3, i < j ∧
      {x : ℕ | 0 < x ∧ IsExactE2Quotient (r i) (a i * x + 1) C ∧
        IsExactE2Quotient (r j) (a j * x + 1) C}.Infinite := by
  by_cases hdist : Pairwise fun i j ↦ a i ≠ a j
  · have hcop_det : ∀ i j, i ≠ j →
        (r i).Coprime ((a i : ℤ) * (1 : ℤ) - (a j : ℤ) * (1 : ℤ)).natAbs := fun i j hij ↦ by
      simpa using hcop_diff i j hij
    have hdisc : Int.linearFormDiscriminant 3 (fun i ↦ (a i : ℤ)) (fun _ ↦ 1) ≠ 0 := by
      refine Int.linearFormDiscriminant_ne_zero_iff.mpr
        ⟨fun i ↦ Nat.cast_ne_zero.mpr (ha i).ne', fun i j hij ↦ ?_⟩
      simp only [mul_one, sub_ne_zero]
      exact_mod_cast hdist hij.ne
    have hadm_out : ∀ p : ℕ, p.Prime → ¬ p ∣ ∏ i, r i →
        Int.linearFormSolutionCount 3 (fun i ↦ (a i : ℤ)) (fun _ ↦ 1) p < p := fun p hp _ ↦ by
      refine Int.linearFormSolutionCount_lt_of_exists_not_dvd (n := 0) hp.pos ?_
      simp only [Nat.cast_zero, mul_zero, zero_add, Finset.prod_const_one]
      exact fun hdvd ↦ hp.not_dvd_one (Int.ofNat_dvd.mp hdvd)
    obtain ⟨i, j, hij, hinf⟩ :=
      exists_infinite_pair_isExactE2Quotient_of_coprime a r (fun _ ↦ 1) ha hr hcop_rr hcop_ra
        hcop_det hdisc hadm_out C
    refine ⟨i, j, hij, hinf.mono ?_⟩
    rintro x ⟨hx, ⟨m₁, hm₁, hq₁⟩, ⟨m₂, hm₂, hq₂⟩⟩
    have heq₁ : a i * x + 1 = m₁ := by exact_mod_cast hm₁
    have heq₂ : a j * x + 1 = m₂ := by exact_mod_cast hm₂
    exact ⟨hx, heq₁ ▸ hq₁, heq₂ ▸ hq₂⟩
  · simp only [Pairwise, not_forall, not_ne_iff] at hdist
    obtain ⟨i₀, j₀, hne, heq⟩ := hdist
    rcases hne.lt_or_gt with hlt | hgt
    · exact ⟨i₀, j₀, hlt,
        (eq_one_and_infinite_isExactE2Quotient_of_eq ha heq
          (hcop_diff i₀ j₀ hlt.ne) (hcop_diff j₀ i₀ hlt.ne')).2.2 C⟩
    · exact ⟨j₀, i₀, hgt,
        (eq_one_and_infinite_isExactE2Quotient_of_eq ha heq.symm
          (hcop_diff j₀ i₀ hgt.ne) (hcop_diff i₀ j₀ hgt.ne')).2.2 C⟩

/-- Divisibility-and-quotient form of
`Nat.exists_infinite_pair_linear_succ_isExactE2Quotient`. -/
@[megatheorem_corollary]
theorem exists_infinite_pair_dvd_and_div_mem_e2Set
    (a r : Fin 3 → ℕ) (ha : ∀ i, 0 < a i) (hr : ∀ i, 0 < r i)
    (hcop_ra : ∀ i, (r i).Coprime (a i))
    (hcop_diff : ∀ i j, i ≠ j → (r i).Coprime ((a i : ℤ) - (a j : ℤ)).natAbs)
    (hcop_rr : Pairwise fun i j ↦ (r i).Coprime (r j))
    (C : ℕ) :
    ∃ i j : Fin 3, i < j ∧
      {x : ℕ | 0 < x ∧ r i ∣ a i * x + 1 ∧ (a i * x + 1) / r i ∈ e2Set C ∧
        r j ∣ a j * x + 1 ∧ (a j * x + 1) / r j ∈ e2Set C}.Infinite := by
  obtain ⟨i, j, hij, hinf⟩ :=
    exists_infinite_pair_linear_succ_isExactE2Quotient a r ha hr hcop_ra hcop_diff hcop_rr C
  refine ⟨i, j, hij, hinf.mono ?_⟩
  rintro x ⟨hx, hi, hj⟩
  rw [isExactE2Quotient_def] at hi hj
  exact ⟨hx, hi.1, hi.2, hj.1, hj.2⟩

end Nat
