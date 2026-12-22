module

public import PaperLib.NumberTheory.LanglandsTrace.CongruenceNormalizer
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Congruence Bottom-Row Multiplicity and Exact Dirichlet Series

For every cofinite one-cusp Fuchsian group $\Gamma \le \mathrm{GL}_2(\mathbb{R})$ lying between
$\Gamma_0(N)$ ($N = h^2 Q$, $h \mid 24$, $Q$ squarefree) and its normalizer:

- Exact bottom-row invariance $\mathcal{A}_\Gamma(c) = \mathcal{A}_{G_N}(c)$ and bijection with
  squarefree-divisor parameters $(e, \gamma)$.
- Exact evaluation and absolute convergence of `bottomRowDirichletSeries Γ s` on
  $\{\mathrm{Re}(s) > 1\}$ via finite induction on `Q.primeFactors`.
-/

@[expose] public section

namespace AutomorphicForm

open PaperLib.AutomorphicForm

section CongruenceBottomRowHelpers

open Complex Filter Matrix Matrix.SpecialLinearGroup OnePoint Real Set Subgroup
open scoped MatrixGroups LSeries.notation

private abbrev gamma0Sub (N : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  (↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ))

private lemma neg_one_mem_gamma0Sub (N : ℕ) : (-1 : GL (Fin 2) ℝ) ∈ gamma0Sub N := by
  change (-1 : GL (Fin 2) ℝ) ∈ Subgroup.map (mapGL ℝ) (CongruenceSubgroup.Gamma0 N)
  rw [Subgroup.mem_map]
  refine ⟨-1, ?_, ?_⟩
  · simp [CongruenceSubgroup.Gamma0_mem]
  · ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma isCusp_mono {H K : Subgroup (GL (Fin 2) ℝ)} (hHK : H ≤ K) {c : OnePoint ℝ}
    (hc : IsCusp c H) : IsCusp c K := by
  obtain ⟨g, hg, hpar, hfix⟩ := hc
  exact ⟨g, hHK hg, hpar, hfix⟩

/-- Every matrix in `normSL (h^2 * Q)` sends $\infty$ to a cusp of $\mathcal{S}\mathcal{L}$. -/
lemma isCusp_SL2Z_of_mem_normSL {h Q : ℕ} (hh : 0 < h) (hh24 : h ∣ 24)
    (hQ : 0 < Q) (hQsq : Squarefree Q) {g : GL (Fin 2) ℝ} (hg : g ∈ normSL (h ^ 2 * Q)) :
    IsCusp (g • (∞ : OnePoint ℝ)) 𝒮ℒ := by
  obtain ⟨e, _, he_pos, α, _, γ, _, _, hg00, _, hg10, _⟩ :=
    (mem_normSL_iff_explicit hh hh24 hQ hQsq g).mp hg
  rw [smul_infty_eq_ite]
  by_cases h10 : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0
  · simp only [h10, ↓reduceIte]
    exact isSingleCuspAtInfty_SL2Z.isCusp_infty
  · simp only [h10, ↓reduceIte, isCusp_SL2Z_iff]
    have hsq_pos : (0 : ℝ) < Real.sqrt e := Real.sqrt_pos.mpr (Nat.cast_pos.mpr he_pos)
    have hsq_ne : Real.sqrt e ≠ 0 := hsq_pos.ne'
    have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
    have hQ_ne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
    have hγ_ne : (γ : ℝ) ≠ 0 := by
      intro h0
      apply h10
      rw [hg10, h0, mul_zero, zero_div]
    let q : ℚ := ((e : ℚ) * (α : ℚ)) / ((h : ℚ) * (Q : ℚ) * (γ : ℚ))
    refine ⟨OnePoint.some q, ?_⟩
    change OnePoint.some (q : ℝ) = OnePoint.some (g 0 0 / g 1 0)
    congr 1
    rw [hg00, hg10]
    dsimp [q]
    push_cast
    field_simp [hsq_ne, hh_ne, hQ_ne, hγ_ne]
    rw [Real.sq_sqrt (Nat.cast_nonneg e)]
    ring

/-- Any upper-triangular element of `normSL (h^2 * Q)` has diagonal entries both $1$ or both $-1$.
-/
lemma normSL_fix_infty_entries {h Q : ℕ} (hh : 0 < h) (hh24 : h ∣ 24)
    (hQ : 0 < Q) (hQsq : Squarefree Q) {p : GL (Fin 2) ℝ} (hp : p ∈ normSL (h ^ 2 * Q))
    (hp10 : (p : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0) :
    (p 0 0 = 1 ∧ p 1 1 = 1) ∨ (p 0 0 = -1 ∧ p 1 1 = -1) := by
  obtain ⟨e, _, he_pos, α, β, γ, d₀, hdet, hp00, _, hp10_eq, hp11⟩ :=
    (mem_normSL_iff_explicit hh hh24 hQ hQsq p).mp hp
  have hsq_ne : Real.sqrt e ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr he_pos)).ne'
  have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  have hQ_ne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  have hγ0 : γ = 0 := by
    have hR : (h : ℝ) * (Q : ℝ) * (γ : ℝ) = 0 := by
      have := hp10_eq.symm.trans hp10
      exact (div_eq_zero_iff.mp this).resolve_right hsq_ne
    have hγR : (γ : ℝ) = 0 := by
      rcases mul_eq_zero.mp hR with h1 | h2
      · exfalso; rcases mul_eq_zero.mp h1 with h1' | h2'
        · exact hh_ne h1'
        · exact hQ_ne h2'
      · exact h2
    exact_mod_cast hγR
  rw [hγ0, mul_zero, sub_zero] at hdet
  have he_dvd1 : (e : ℤ) ∣ 1 := ⟨α * d₀, by linear_combination -hdet⟩
  have he1 : e = 1 := by
    have hle : e ≤ 1 := by
      have : (e : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one he_dvd1
      omega
    omega
  subst he1
  have hαd : α * d₀ = 1 := by simpa using hdet
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hαd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; simp [hp00, hp11]
  · right; simp [hp00, hp11]

/-- For a squarefree natural number $n$, every prime exponent in `n.factorization` is at most $1$.
-/
lemma squarefree_factorization_le_one {n : ℕ} (hn : Squarefree n) (q : ℕ) :
    n.factorization q ≤ 1 := by
  by_cases hq : q.Prime
  · by_contra hgt
    have h2 : 2 ≤ n.factorization q := by omega
    have hq2 : q ^ 2 ∣ n := (hq.pow_dvd_iff_le_factorization hn.ne_zero).mpr h2
    have hunit : IsUnit q := hn q (by simpa [sq] using hq2)
    exact hq.not_isUnit hunit
  · rw [Nat.factorization_eq_zero_of_not_prime n hq]
    omega

/-- For a cofinite one-cusp congruence group $\Gamma$ of level $N = h^2 Q$, the bottom-row
multiplicity $\mathcal{A}_\Gamma(c)$ coincides with $\mathcal{A}_{G_N}(c)$ for all
$c \in \mathbb{R}$. -/
theorem bottomRowCount_eq_normSL {N h Q : ℕ} {Γ : Subgroup (GL (Fin 2) ℝ)}
    (hΓ : IsCofiniteOneCuspGroup Γ) (hcong : IsBetweenGamma0AndNormalizer N Γ)
    (hh : 0 < h) (hh24 : h ∣ 24) (hQ : 0 < Q) (hQsq : Squarefree Q) (hN : N = h ^ 2 * Q)
    (c : ℝ) :
    bottomRowCount Γ c = bottomRowCount (normSL N) c := by
  subst hN
  rw [bottomRowCount_def, bottomRowCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun d ↦ ?_)
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨g, hg, h10, h11⟩
    exact ⟨g, le_normSL hΓ hcong hg, h10, h11⟩
  · rintro ⟨x, hx, hx10, hx11⟩
    have hxinv : x⁻¹ ∈ normSL (h ^ 2 * Q) := Subgroup.inv_mem _ hx
    have hcusp_SL : IsCusp (x⁻¹ • (∞ : OnePoint ℝ)) 𝒮ℒ :=
      isCusp_SL2Z_of_mem_normSL hh hh24 hQ hQsq hxinv
    have hcusp_Γ : IsCusp (x⁻¹ • (∞ : OnePoint ℝ)) Γ :=
      isCusp_mono hcong.gamma0_le (isCusp_of_rat_gamma0GL hcong.one_le _ hcusp_SL)
    obtain ⟨γ, hγ, hγ_fix⟩ := hΓ.isSingleCuspAtInfty.exists_smul_eq_infty hcusp_Γ
    let p : GL (Fin 2) ℝ := x * γ⁻¹
    have hp : p ∈ normSL (h ^ 2 * Q) :=
      Subgroup.mul_mem _ hx (Subgroup.inv_mem _ (le_normSL hΓ hcong hγ))
    have hp_fix : p • (∞ : OnePoint ℝ) = ∞ := by
      have hpinv : p⁻¹ • (∞ : OnePoint ℝ) = ∞ := by
        change (x * γ⁻¹)⁻¹ • (∞ : OnePoint ℝ) = ∞
        rw [_root_.mul_inv_rev, inv_inv, mul_smul, hγ_fix]
      calc p • (∞ : OnePoint ℝ) = p • (p⁻¹ • (∞ : OnePoint ℝ)) := by rw [hpinv]
        _ = ∞ := smul_inv_smul p ∞
    have hp10 : (p : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := smul_infty_eq_self_iff.mp hp_fix
    have hx_eq : x = p * γ := by simp [p]
    have hrow (j : Fin 2) : x 1 j = p 1 1 * γ 1 j := by
      have hm : (x : Matrix (Fin 2) (Fin 2) ℝ) 1 j =
          ((p : Matrix (Fin 2) (Fin 2) ℝ) * (γ : Matrix (Fin 2) (Fin 2) ℝ)) 1 j := by
        rw [hx_eq]; rfl
      rw [hm, Matrix.mul_apply, Fin.sum_univ_two, hp10, zero_mul, zero_add]
    rcases normSL_fix_infty_entries hh hh24 hQ hQsq hp hp10 with ⟨_, hp11⟩ | ⟨_, hp11⟩
    · refine ⟨γ, hγ, ?_, ?_⟩
      · rw [← hx10, hrow 0, hp11, one_mul]
      · rw [← hx11, hrow 1, hp11, one_mul]
    · let negγ : GL (Fin 2) ℝ := (-1 : GL (Fin 2) ℝ) * γ
      have hneg_ent (j : Fin 2) : (negγ : Matrix (Fin 2) (Fin 2) ℝ) 1 j = -γ 1 j := by
        change (((-1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
          (γ : Matrix (Fin 2) (Fin 2) ℝ)) 1 j = -γ 1 j
        fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      refine ⟨negγ, Γ.mul_mem (hcong.gamma0_le (neg_one_mem_gamma0Sub _)) hγ, ?_, ?_⟩
      · rw [hneg_ent 0, ← hx10, hrow 0, hp11]; ring
      · rw [hneg_ent 1, ← hx11, hrow 1, hp11]; ring

/-! ### Bottom-row parametrization and count for `normSL (h^2 * Q)` -/

private abbrev BottomParam (Q : ℕ) :=
  {p : ℕ × ℕ // p.1 ∣ Q ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2}

private noncomputable def bottomC (h Q : ℕ) (p : BottomParam Q) : ℝ :=
  (h : ℝ) * ((Q / p.val.1 : ℕ) : ℝ) * Real.sqrt p.val.1 * (p.val.2 : ℝ)

private lemma bottomC_eq_div_sqrt {h Q : ℕ} (p : BottomParam Q) :
    bottomC h Q p = (h : ℝ) * (Q : ℝ) * (p.val.2 : ℝ) / Real.sqrt p.val.1 := by
  rcases p with ⟨⟨e, γ⟩, he_dvd, _, _⟩
  by_cases he0 : e = 0
  · subst he0; simp [bottomC]
  · have he_pos : 0 < e := Nat.pos_of_ne_zero he0
    have hsq_ne : Real.sqrt e ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr he_pos)).ne'
    have hQeq : ((Q / e : ℕ) : ℝ) * (e : ℝ) = (Q : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel he_dvd
    dsimp [bottomC]
    rw [eq_div_iff hsq_ne]
    calc (h : ℝ) * ((Q / e : ℕ) : ℝ) * Real.sqrt e * (γ : ℝ) * Real.sqrt e
        = (h : ℝ) * (((Q / e : ℕ) : ℝ) * (Real.sqrt e * Real.sqrt e)) * (γ : ℝ) := by ring
      _ = (h : ℝ) * (((Q / e : ℕ) : ℝ) * (e : ℝ)) * (γ : ℝ) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg e)]
      _ = (h : ℝ) * (Q : ℝ) * (γ : ℝ) := by rw [hQeq]

private lemma bottomC_pos {h Q : ℕ} (hh : 0 < h) (hQ : 0 < Q) (p : BottomParam Q) :
    0 < bottomC h Q p := by
  rcases p with ⟨⟨e, γ⟩, he_dvd, hγ_pos, _⟩
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hQ
  have hQe_pos : 0 < Q / e := Nat.div_pos (Nat.le_of_dvd hQ he_dvd) he_pos
  dsimp [bottomC]
  positivity

private lemma bottomC_injective {h Q : ℕ} (hh : 0 < h) (hQ : 0 < Q) (hQsq : Squarefree Q) :
    Function.Injective (bottomC h Q) := by
  rintro ⟨⟨e₁, γ₁⟩, he₁, hγ₁, _⟩ ⟨⟨e₂, γ₂⟩, he₂, hγ₂, _⟩ heq
  have he₁_pos : 0 < e₁ := Nat.pos_of_dvd_of_pos he₁ hQ
  have he₂_pos : 0 < e₂ := Nat.pos_of_dvd_of_pos he₂ hQ
  have hsq : (bottomC h Q ⟨(e₁, γ₁), he₁, hγ₁, ‹_›⟩) ^ 2 =
      (bottomC h Q ⟨(e₂, γ₂), he₂, hγ₂, ‹_›⟩) ^ 2 := by rw [heq]
  have hsq_eval (e γ : ℕ) (he : e ∣ Q) :
      ((h : ℝ) * ((Q / e : ℕ) : ℝ) * Real.sqrt e * (γ : ℝ)) ^ 2 =
        ((h ^ 2 * Q * ((Q / e) * γ ^ 2) : ℕ) : ℝ) := by
    have hQe : ((Q / e : ℕ) : ℝ) * (e : ℝ) = (Q : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel he
    push_cast
    calc ((h : ℝ) * ((Q / e : ℕ) : ℝ) * Real.sqrt e * (γ : ℝ)) ^ 2
        = (h : ℝ) ^ 2 * (((Q / e : ℕ) : ℝ) * (Real.sqrt e) ^ 2) *
            (((Q / e : ℕ) : ℝ) * (γ : ℝ) ^ 2) := by ring
      _ = (h : ℝ) ^ 2 * (((Q / e : ℕ) : ℝ) * (e : ℝ)) *
            (((Q / e : ℕ) : ℝ) * (γ : ℝ) ^ 2) := by rw [Real.sq_sqrt (Nat.cast_nonneg e)]
      _ = (h : ℝ) ^ 2 * (Q : ℝ) * (((Q / e : ℕ) : ℝ) * (γ : ℝ) ^ 2) := by rw [hQe]
  dsimp [bottomC] at hsq
  rw [hsq_eval e₁ γ₁ he₁, hsq_eval e₂ γ₂ he₂] at hsq
  have hnat : h ^ 2 * Q * ((Q / e₁) * γ₁ ^ 2) = h ^ 2 * Q * ((Q / e₂) * γ₂ ^ 2) := by
    exact_mod_cast hsq
  have hmul : (Q / e₁) * γ₁ ^ 2 = (Q / e₂) * γ₂ ^ 2 :=
    Nat.eq_of_mul_eq_mul_left (by positivity) hnat
  have hQe₁_pos : 0 < Q / e₁ := Nat.div_pos (Nat.le_of_dvd hQ he₁) he₁_pos
  have hQe₂_pos : 0 < Q / e₂ := Nat.div_pos (Nat.le_of_dvd hQ he₂) he₂_pos
  have hQe₁_sq : Squarefree (Q / e₁) := hQsq.squarefree_of_dvd (Nat.div_dvd_of_dvd he₁)
  have hQe₂_sq : Squarefree (Q / e₂) := hQsq.squarefree_of_dvd (Nat.div_dvd_of_dvd he₂)
  have hQe_eq : Q / e₁ = Q / e₂ := by
    apply Nat.eq_of_factorization_eq hQe₁_pos.ne' hQe₂_pos.ne'
    intro q
    have hfac := congrArg (fun n : ℕ ↦ n.factorization q) hmul
    rw [Nat.factorization_mul hQe₁_pos.ne' (pow_ne_zero 2 hγ₁.ne'),
      Nat.factorization_mul hQe₂_pos.ne' (pow_ne_zero 2 hγ₂.ne'),
      add_apply, add_apply, Nat.factorization_pow, Nat.factorization_pow,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at hfac
    have hle1 := squarefree_factorization_le_one hQe₁_sq q
    have hle2 := squarefree_factorization_le_one hQe₂_sq q
    omega
  have he_eq : e₁ = e₂ := by
    have h1 := Nat.div_mul_cancel he₁
    have h2 := Nat.div_mul_cancel he₂
    rw [hQe_eq] at h1
    exact Nat.eq_of_mul_eq_mul_left hQe₂_pos (h1.trans h2.symm)
  have hγ_eq : γ₁ = γ₂ := by
    rw [hQe_eq] at hmul
    have hsqγ : γ₁ ^ 2 = γ₂ ^ 2 := Nat.eq_of_mul_eq_mul_left hQe₂_pos hmul
    nlinarith
  exact Subtype.ext (Prod.ext he_eq hγ_eq)

private lemma card_filter_coprime_mul (h M : ℕ) (hM : 0 < M) :
    (Finset.filter M.Coprime (Finset.range (h * M))).card = h * M.totient := by
  induction h with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul, ← ih]
    have hsplit : Finset.filter M.Coprime (Finset.range (k * M + M)) =
        Finset.filter M.Coprime (Finset.range (k * M)) ∪
          (Finset.filter M.Coprime (Finset.range M)).image (fun r ↦ k * M + r) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hx, hcop⟩
        by_cases hlt : x < k * M
        · exact Or.inl ⟨hlt, hcop⟩
        · right
          refine ⟨x - k * M, ⟨by omega, ?_⟩, by omega⟩
          have hx_eq : x = (x - k * M) + M * k := by rw [mul_comm M k]; omega
          rw [hx_eq, Nat.coprime_add_mul_left_right] at hcop
          exact hcop
      · rintro (⟨hlt, hcop⟩ | ⟨r, ⟨hr, hcop⟩, rfl⟩)
        · exact ⟨by omega, hcop⟩
        · refine ⟨by omega, ?_⟩
          rw [add_comm, mul_comm k M, Nat.coprime_add_mul_left_right]
          exact hcop
    rw [hsplit, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_left_cancel h),
      ← Nat.totient_eq_card_coprime]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hx1 hx2
    rcases hx2 with ⟨r, _, rfl⟩
    omega

private lemma mkGL_of_det_one {a b c d : ℝ} (hdet : a * d - b * c = 1) :
    ∃ g : GL (Fin 2) ℝ, g 0 0 = a ∧ g 0 1 = b ∧ g 1 0 = c ∧ g 1 1 = d := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![c, d]]
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![d, -b], ![-c, a]]
  have hMN : M * N = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [M, N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true] <;>
      first | ring1 | linear_combination hdet
  have hNM : N * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [M, N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.one_apply_ne,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true] <;>
      first | ring1 | linear_combination hdet
  exact ⟨⟨M, N, hMN, hNM⟩, rfl, rfl, rfl, rfl⟩

private lemma bottomRowCount_normSL_bottomC {h Q : ℕ} (hh : 0 < h) (hh24 : h ∣ 24)
    (hQ : 0 < Q) (hQsq : Squarefree Q) (p : BottomParam Q) :
    bottomRowCount (normSL (h ^ 2 * Q)) (bottomC h Q p) =
      h * ((Q / p.val.1) * p.val.2).totient := by
  rcases p with ⟨⟨e, γ⟩, he_dvd, hγ_pos, hcop_eγ⟩
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hQ
  have hQe_pos : 0 < Q / e := Nat.div_pos (Nat.le_of_dvd hQ he_dvd) he_pos
  have hsq_pos : (0 : ℝ) < Real.sqrt e := Real.sqrt_pos.mpr (Nat.cast_pos.mpr he_pos)
  set M : ℕ := (Q / e) * γ
  have hM_pos : 0 < M := Nat.mul_pos hQe_pos hγ_pos
  rw [bottomRowCount_def, ← card_filter_coprime_mul h M hM_pos]
  let S : Finset ℝ := (Finset.filter M.Coprime (Finset.range (h * M))).image
    (fun k : ℕ ↦ Real.sqrt e * (k : ℝ))
  have heq (d : ℝ) :
      (0 ≤ d ∧ d < bottomC h Q ⟨(e, γ), he_dvd, hγ_pos, hcop_eγ⟩ ∧
        ∃ g ∈ normSL (h ^ 2 * Q),
          (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = bottomC h Q ⟨(e, γ), he_dvd, hγ_pos, hcop_eγ⟩ ∧
          (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = d) ↔
      d ∈ S := by
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hd0, hdc, g, hg, hg10, hg11⟩
      obtain ⟨e', he'_dvd, he'_pos, α', β', γ', d', hdet', _, _, hg10', hg11'⟩ :=
        (mem_normSL_iff_explicit hh hh24 hQ hQsq g).mp hg
      have hc_pos : 0 < bottomC h Q ⟨(e, γ), he_dvd, hγ_pos, hcop_eγ⟩ :=
        bottomC_pos hh hQ ⟨(e, γ), he_dvd, hγ_pos, hcop_eγ⟩
      have hsq'_pos : (0 : ℝ) < Real.sqrt e' := Real.sqrt_pos.mpr (Nat.cast_pos.mpr he'_pos)
      have hγ'_posR : (0 : ℝ) < (γ' : ℝ) := by
        have hpos : 0 < (h : ℝ) * (Q : ℝ) * (γ' : ℝ) / Real.sqrt e' := by
          rw [← hg10', hg10]; exact hc_pos
        have hnum : 0 < (h : ℝ) * (Q : ℝ) * (γ' : ℝ) :=
          (div_pos_iff_of_pos_right hsq'_pos).mp hpos
        exact pos_of_mul_pos_right hnum (by positivity)
      have hγ'_posZ : 0 < γ' := by exact_mod_cast hγ'_posR
      have hγ'_nat : (γ'.toNat : ℤ) = γ' := Int.toNat_of_nonneg hγ'_posZ.le
      have hγ'_toNat_pos : 0 < γ'.toNat := by omega
      have hcop_e'γ' : Nat.Coprime e' γ'.toNat := by
        rw [← Nat.isCoprime_iff_coprime, hγ'_nat]
        exact ⟨α' * d', -((Q / e' : ℕ) : ℤ) * β', by linear_combination hdet'⟩
      let p' : BottomParam Q := ⟨(e', γ'.toNat), he'_dvd, hγ'_toNat_pos, hcop_e'γ'⟩
      have hp'_eq : bottomC h Q p' = bottomC h Q ⟨(e, γ), he_dvd, hγ_pos, hcop_eγ⟩ := by
        rw [bottomC_eq_div_sqrt, ← hg10, hg10']
        have : (γ'.toNat : ℝ) = (γ' : ℝ) := by exact_mod_cast hγ'_nat
        simp [p', this]
      have hsub := bottomC_injective hh hQ hQsq hp'_eq
      have he'_eq : e' = e := congrArg (fun x : BottomParam Q ↦ x.val.1) hsub
      have hγ'_eq_nat : γ'.toNat = γ := congrArg (fun x : BottomParam Q ↦ x.val.2) hsub
      rcases he'_eq with rfl
      have hγ'_eq : γ' = (γ : ℤ) := by rw [← hγ'_nat, hγ'_eq_nat]
      rw [hγ'_eq] at hdet'
      have hd_eq : d = Real.sqrt e' * (d' : ℝ) := hg11.symm.trans hg11'
      have hd'_nn : (0 : ℝ) ≤ (d' : ℝ) :=
        nonneg_of_mul_nonneg_right (hd_eq ▸ hd0) hsq_pos
      have hd'_lt : (d' : ℝ) < ((h * M : ℕ) : ℝ) := by
        have hltR : Real.sqrt e' * (d' : ℝ) < Real.sqrt e' * ((h * M : ℕ) : ℝ) := by
          rw [← hd_eq]
          convert hdc using 1
          dsimp [bottomC, M]; push_cast; ring
        exact lt_of_mul_lt_mul_left hltR hsq_pos.le
      have hd'_nnZ : 0 ≤ d' := by exact_mod_cast hd'_nn
      have hd'_nat : (d'.toNat : ℤ) = d' := Int.toNat_of_nonneg hd'_nnZ
      have hk_lt : d'.toNat < h * M := by
        have hZ : d' < ((h * M : ℕ) : ℤ) := by exact_mod_cast hd'_lt
        omega
      have hcop_Mk : M.Coprime d'.toNat := by
        rw [← Nat.isCoprime_iff_coprime, hd'_nat]
        refine ⟨-β', (e' : ℤ) * α', ?_⟩
        dsimp [M]; rw [Int.natCast_ediv] at hdet'; linear_combination hdet'
      refine ⟨d'.toNat, ⟨hk_lt, hcop_Mk⟩, ?_⟩
      rw [hd_eq]
      have : (d'.toNat : ℝ) = (d' : ℝ) := by exact_mod_cast hd'_nat
      rw [this]
    · rintro ⟨k, ⟨hk_lt, hcop_Mk⟩, rfl⟩
      have hcop_eQ : Nat.Coprime e (Q / e) := by
        have hmul : e * (Q / e) = Q := Nat.mul_div_cancel' he_dvd
        exact Nat.coprime_of_squarefree_mul (hmul.symm ▸ hQsq)
      have hcop_eM : Nat.Coprime e M := hcop_eQ.mul_right hcop_eγ
      have hcop_ekM : Nat.Coprime (e * k) M := hcop_eM.mul_left hcop_Mk.symm
      obtain ⟨α, β', hbez⟩ := Nat.isCoprime_iff_coprime.mpr hcop_ekM
      have hdet_int : (e : ℤ) * α * (k : ℤ) - ((Q / e : ℕ) : ℤ) * (-β') * (γ : ℤ) = 1 := by
        dsimp [M] at hbez
        rw [Int.natCast_ediv]
        linear_combination hbez
      have hsq_ne : Real.sqrt e ≠ 0 := hsq_pos.ne'
      have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
      have hQeR : ((Q / e : ℕ) : ℝ) * (e : ℝ) = (Q : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel he_dvd
      have hdetR : (Real.sqrt e * (α : ℝ)) * (Real.sqrt e * (k : ℝ)) -
          ((-β' : ℤ) : ℝ) / ((h : ℝ) * Real.sqrt e) *
            ((h : ℝ) * (Q : ℝ) * (γ : ℝ) / Real.sqrt e) = 1 := by
        have hdet_cast : (e : ℝ) * (α : ℝ) * (k : ℝ) -
            ((Q / e : ℕ) : ℝ) * ((-β' : ℤ) : ℝ) * (γ : ℝ) = 1 := by
          have h := congrArg (Int.cast : ℤ → ℝ) hdet_int
          simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one] using h
        have h1 : (Real.sqrt e * (α : ℝ)) * (Real.sqrt e * (k : ℝ)) =
            (e : ℝ) * (α : ℝ) * (k : ℝ) := by
          calc (Real.sqrt e * (α : ℝ)) * (Real.sqrt e * (k : ℝ))
              = (Real.sqrt e * Real.sqrt e) * (α : ℝ) * (k : ℝ) := by ring
            _ = (e : ℝ) * (α : ℝ) * (k : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg e)]
        have h2 : ((-β' : ℤ) : ℝ) / ((h : ℝ) * Real.sqrt e) *
            ((h : ℝ) * (Q : ℝ) * (γ : ℝ) / Real.sqrt e) =
            ((Q / e : ℕ) : ℝ) * ((-β' : ℤ) : ℝ) * (γ : ℝ) := by
          field_simp [hh_ne, hsq_ne]
          rw [← hQeR, Real.sq_sqrt (Nat.cast_nonneg e)]
          ring
        linarith
      obtain ⟨g, hg00, hg01, hg10, hg11⟩ := mkGL_of_det_one hdetR
      have hg_mem : g ∈ normSL (h ^ 2 * Q) :=
        (mem_normSL_iff_explicit hh hh24 hQ hQsq g).mpr
          ⟨e, he_dvd, he_pos, α, -β', (γ : ℤ), (k : ℤ), hdet_int, hg00, hg01,
            by simpa using hg10, by simpa using hg11⟩
      refine ⟨by positivity, ?_, g, hg_mem, ?_, hg11⟩
      · have hk_ltR : (k : ℝ) < ((h * M : ℕ) : ℝ) := Nat.cast_lt.mpr hk_lt
        have hmul_lt := mul_lt_mul_of_pos_left hk_ltR hsq_pos
        convert hmul_lt using 1
        dsimp [bottomC, M]; push_cast; ring
      · rw [hg10, bottomC_eq_div_sqrt]
  rw [Nat.card_congr (Equiv.subtypeEquivRight heq), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by
      have : ((_ : ℕ) : ℝ) = ((_ : ℕ) : ℝ) := mul_left_cancel₀ hsq_pos.ne' h
      exact_mod_cast this)]

private noncomputable def bottomParamEquiv {N h Q : ℕ} {Γ : Subgroup (GL (Fin 2) ℝ)}
    (hΓ : IsCofiniteOneCuspGroup Γ) (hcong : IsBetweenGamma0AndNormalizer N Γ)
    (hh : 0 < h) (hh24 : h ∣ 24) (hQ : 0 < Q) (hQsq : Squarefree Q) (hN : N = h ^ 2 * Q) :
    BottomParam Q ≃ {x : ℝ // 0 < x ∧ bottomRowCount Γ x ≠ 0} := by
  refine Equiv.ofBijective
    (fun p ↦ ⟨bottomC h Q p, bottomC_pos hh hQ p, ?_⟩) ⟨?_, ?_⟩
  · rw [bottomRowCount_eq_normSL hΓ hcong hh hh24 hQ hQsq hN, hN,
      bottomRowCount_normSL_bottomC hh hh24 hQ hQsq p]
    have he_pos : 0 < p.val.1 := Nat.pos_of_dvd_of_pos p.property.1 hQ
    have hQe_pos : 0 < Q / p.val.1 := Nat.div_pos (Nat.le_of_dvd hQ p.property.1) he_pos
    exact (Nat.mul_pos hh (Nat.totient_pos.mpr (Nat.mul_pos hQe_pos p.property.2.1))).ne'
  · intro p₁ p₂ hp
    exact bottomC_injective hh hQ hQsq (congrArg Subtype.val hp)
  · rintro ⟨x, hx_pos, hx_ne⟩
    rw [bottomRowCount_eq_normSL hΓ hcong hh hh24 hQ hQsq hN, hN, bottomRowCount_def] at hx_ne
    have hnonempty : Nonempty {d : ℝ // 0 ≤ d ∧ d < x ∧ ∃ g ∈ normSL (h ^ 2 * Q),
        (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = x ∧ (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = d} := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      exact hx_ne (Nat.card_eq_zero.mpr (Or.inl hempty))
    rcases hnonempty with ⟨⟨d, _, _, g, hg, hg10, _⟩⟩
    obtain ⟨e, he_dvd, he_pos, α, β, γ, d₀, hdet, _, _, hg10', _⟩ :=
      (mem_normSL_iff_explicit hh hh24 hQ hQsq g).mp hg
    have hsq_pos : (0 : ℝ) < Real.sqrt e := Real.sqrt_pos.mpr (Nat.cast_pos.mpr he_pos)
    have hγ_posR : (0 : ℝ) < (γ : ℝ) := by
      have hpos : 0 < (h : ℝ) * (Q : ℝ) * (γ : ℝ) / Real.sqrt e := by
        rw [← hg10', hg10]; exact hx_pos
      exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right hsq_pos).mp hpos) (by positivity)
    have hγ_posZ : 0 < γ := by exact_mod_cast hγ_posR
    have hγ_nat : (γ.toNat : ℤ) = γ := Int.toNat_of_nonneg hγ_posZ.le
    have hcop : Nat.Coprime e γ.toNat := by
      rw [← Nat.isCoprime_iff_coprime, hγ_nat]
      exact ⟨α * d₀, -((Q / e : ℕ) : ℤ) * β, by linear_combination hdet⟩
    refine ⟨⟨(e, γ.toNat), he_dvd, by omega, hcop⟩, Subtype.ext ?_⟩
    dsimp only
    rw [bottomC_eq_div_sqrt, ← hg10, hg10']
    have : (γ.toNat : ℝ) = (γ : ℝ) := by exact_mod_cast hγ_nat
    simp [this]

/-! ### Exact Dirichlet series evaluation by finite induction on `Q.primeFactors` -/

private lemma ofReal_mul_cpow {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (w : ℂ) :
    (((x * y : ℝ) : ℂ) ^ w) = (x : ℂ) ^ w * (y : ℂ) ^ w := by
  have hxy : 0 < x * y := mul_pos hx hy
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxy.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    ← Complex.exp_add, ← Complex.ofReal_log hxy.le, ← Complex.ofReal_log hx.le,
    ← Complex.ofReal_log hy.le, Real.log_mul hx.ne' hy.ne', Complex.ofReal_add, add_mul]

private lemma ofReal_sqrt_cpow_neg_two {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ((Real.sqrt x : ℝ) : ℂ) ^ (-2 * s) = (x : ℂ) ^ (-s) := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hsq.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hsq.le, ← Complex.ofReal_log hx.le, Real.log_sqrt hx.le,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  congr 1
  ring

private noncomputable def totientTailTerm (a b : ℕ) (s : ℂ) (γ : ℕ) : ℂ :=
  if 0 < γ ∧ Nat.Coprime a γ then (((b * γ).totient : ℕ) : ℂ) * (γ : ℂ) ^ (-2 * s) else 0

private noncomputable def totientTailSum (a b : ℕ) (s : ℂ) : ℂ :=
  ∑' γ : ℕ, totientTailTerm a b s γ

private lemma summable_norm_totientTailTerm (a b : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun γ : ℕ ↦ ‖totientTailTerm a b s γ‖) := by
  have hrp : Summable (fun γ : ℕ ↦ (b : ℝ) * ((γ : ℝ) ^ (2 * s.re - 1))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left (b : ℝ)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun γ ↦ ?_) hrp
  dsimp [totientTailTerm]
  split_ifs with h
  · have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr h.1
    rw [norm_mul, Complex.norm_natCast, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hγ_pos (-2 * s)]
    have hre : (-2 * s).re = -2 * s.re := by simp
    rw [hre]
    have htot : ((b * γ).totient : ℝ) ≤ (b : ℝ) * (γ : ℝ) := by
      exact_mod_cast Nat.totient_le (b * γ)
    calc ((b * γ).totient : ℝ) * (γ : ℝ) ^ (-2 * s.re)
        ≤ ((b : ℝ) * (γ : ℝ)) * (γ : ℝ) ^ (-2 * s.re) :=
          mul_le_mul_of_nonneg_right htot (Real.rpow_nonneg hγ_pos.le _)
      _ = (b : ℝ) * ((γ : ℝ) ^ (1 : ℝ) * (γ : ℝ) ^ (-2 * s.re)) := by
          rw [Real.rpow_one]; ring
      _ = (b : ℝ) * ((γ : ℝ) ^ (2 * s.re - 1))⁻¹ := by
          rw [← Real.rpow_add hγ_pos, ← Real.rpow_neg hγ_pos.le]
          congr 2; ring
  · rw [norm_zero]; positivity

private lemma totientTailSum_one_one {s : ℂ} (hs : 1 < s.re) :
    totientTailSum 1 1 s = riemannZeta (2 * s - 1) / riemannZeta (2 * s) := by
  have h2s : 1 < (2 * s).re := by simp; linarith
  have h2s1 : 1 < (2 * s - 1).re := by simp; linarith
  have hsum_phi : LSeriesSummable (fun n : ℕ ↦ (n.totient : ℂ)) (2 * s) := by
    rw [LSeriesSummable, ← summable_norm_iff]
    refine (summable_norm_totientTailTerm 1 1 hs).congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [totientTailTerm]
    · simp [totientTailTerm, Nat.pos_of_ne_zero hn, LSeries.term_of_ne_zero hn,
        Complex.cpow_neg, div_eq_mul_inv]
  have hsum_one : LSeriesSummable (1 : ℕ → ℂ) (2 * s) :=
    LSeriesSummable_one_iff.mpr h2s
  have hconv := LSeries_convolution' hsum_phi hsum_one
  have hconv_fn : ((fun n : ℕ ↦ (n.totient : ℂ)) ⍟ (1 : ℕ → ℂ)) = fun n : ℕ ↦ (n : ℂ) := by
    rw [LSeries.convolution_def]
    ext n
    simp only [Pi.one_apply, mul_one]
    have hdiv : ∑ p ∈ n.divisorsAntidiagonal, (p.1.totient : ℂ) =
        ∑ d ∈ n.divisors, (d.totient : ℂ) := by
      refine Finset.sum_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h1 ↦ ?_)
        (fun d hd ↦ ?_) (fun _ _ ↦ rfl)
      · exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisorsAntidiagonal.mp hp).1 ▸ dvd_mul_right _ _,
          (Nat.mem_divisorsAntidiagonal.mp hp).2⟩
      · obtain ⟨hm1, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hp₁
        obtain ⟨hm2, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp₂
        have hp1_pos : 0 < p₁.1 := Nat.pos_of_ne_zero
          (fun h0 ↦ hn0 (by rw [h0, zero_mul] at hm1; exact hm1.symm))
        rw [h1] at hm1
        exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left (h1 ▸ hp1_pos) (hm1.trans hm2.symm))
      · obtain ⟨hd_dvd, hn0⟩ := Nat.mem_divisors.mp hd
        exact ⟨(d, n / d), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hd_dvd, hn0⟩, rfl⟩
    rw [hdiv]
    exact_mod_cast Nat.sum_totient n
  have hL_id : LSeries (fun n : ℕ ↦ (n : ℂ)) (2 * s) = riemannZeta (2 * s - 1) := by
    rw [← LSeries_one_eq_riemannZeta h2s1, LSeries, LSeries]
    congr 1; ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply]
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hcpow_ne : (n : ℂ) ^ (2 * s) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hnC]; exact Complex.exp_ne_zero _
      rw [Complex.cpow_sub _ _ hnC, Complex.cpow_one]
      field_simp [hnC, hcpow_ne]
  have hL_phi : LSeries (fun n : ℕ ↦ (n.totient : ℂ)) (2 * s) = totientTailSum 1 1 s := by
    rw [LSeries, totientTailSum]
    congr 1; ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [totientTailTerm]
    · simp [totientTailTerm, Nat.pos_of_ne_zero hn, LSeries.term_of_ne_zero hn,
        Complex.cpow_neg, div_eq_mul_inv]
  rw [hconv_fn, hL_id, hL_phi, LSeries_one_eq_riemannZeta h2s] at hconv
  have hζ_ne : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h2s
  exact eq_div_of_mul_eq hζ_ne hconv.symm

private lemma totientTailSum_split_prime {p a b : ℕ} (hp : p.Prime)
    (hpa : ¬ p ∣ a) (hpb : ¬ p ∣ b) {s : ℂ} (hs : 1 < s.re) :
    (1 - (p : ℂ) ^ (-2 * s)) * totientTailSum (p * a) b s =
      (1 - (p : ℂ) ^ (1 - 2 * s)) * totientTailSum a b s ∧
    (1 - (p : ℂ) ^ (-2 * s)) * totientTailSum a (p * b) s =
      ((p : ℂ) - 1) * totientTailSum a b s := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hsum_ab : Summable (totientTailTerm a b s) :=
    (summable_norm_totientTailTerm a b hs).of_norm
  have hsum_pab : Summable (totientTailTerm (p * a) b s) :=
    (summable_norm_totientTailTerm (p * a) b hs).of_norm
  let fDiv : ℕ → ℂ := fun γ ↦ if p ∣ γ then totientTailTerm a b s γ else 0
  have hterm_split (γ : ℕ) :
      totientTailTerm a b s γ = totientTailTerm (p * a) b s γ + fDiv γ := by
    dsimp [totientTailTerm, fDiv]
    by_cases hpd : p ∣ γ
    · have hnotcop : ¬ Nat.Coprime (p * a) γ := by
        intro hc
        exact hp.not_dvd_one (hc.coprime_mul_right.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpd)
      simp [hpd, hnotcop]
    · have hcop_p : Nat.Coprime p γ := hp.coprime_iff_not_dvd.mpr hpd
      have hiff : Nat.Coprime (p * a) γ ↔ Nat.Coprime a γ := by
        rw [Nat.coprime_mul_iff_left, and_iff_right hcop_p]
      simp [hpd, hiff]
  have hfDiv_sum : ∑' γ : ℕ, fDiv γ = (p : ℂ) ^ (-2 * s) * totientTailSum a (p * b) s := by
    have hinj : Function.Injective (fun m : ℕ ↦ p * m) :=
      fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h
    have hsupp : Function.support fDiv ⊆ Set.range (fun m : ℕ ↦ p * m) := by
      intro γ hγ
      dsimp [fDiv] at hγ
      by_contra hnot
      have hndvd : ¬ p ∣ γ := fun ⟨m, hm⟩ ↦ hnot ⟨m, hm.symm⟩
      simp [hndvd] at hγ
    rw [← hinj.tsum_eq hsupp, totientTailSum, ← tsum_mul_left]
    congr 1; ext m
    dsimp [fDiv, totientTailTerm]
    simp only [dvd_mul_right, ↓reduceIte]
    have hcop_ap : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hpa).symm
    have hiff : (0 < p * m ∧ Nat.Coprime a (p * m)) ↔ (0 < m ∧ Nat.Coprime a m) := by
      rw [Nat.mul_pos_iff_of_pos_left hp.pos, Nat.coprime_mul_iff_right, and_iff_right hcop_ap]
    by_cases h2 : 0 < m ∧ Nat.Coprime a m
    · have h1 : 0 < p * m ∧ Nat.Coprime a (p * m) := hiff.mpr h2
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr h2.1
      simp only [eq_true h1, eq_true h2, ↓reduceIte]
      rw [show b * (p * m) = p * b * m by ring, Nat.cast_mul,
        show ((p : ℂ) * (m : ℂ)) = (((p : ℝ) * (m : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        ofReal_mul_cpow hp_pos hm_pos]
      simp only [Complex.ofReal_natCast]
      ring
    · have h1 : ¬ (0 < p * m ∧ Nat.Coprime a (p * m)) := fun h ↦ h2 (hiff.mp h)
      simp only [eq_false h1, eq_false h2, ↓reduceIte, mul_zero]
  have hsum_fDiv : Summable fDiv := by
    have heq : fDiv = fun γ ↦ totientTailTerm a b s γ - totientTailTerm (p * a) b s γ := by
      ext γ; linear_combination -(hterm_split γ)
    rw [heq]
    exact hsum_ab.sub hsum_pab
  have heq1 : totientTailSum a b s =
      totientTailSum (p * a) b s + (p : ℂ) ^ (-2 * s) * totientTailSum a (p * b) s := by
    rw [← hfDiv_sum, totientTailSum, totientTailSum, ← hsum_pab.tsum_add hsum_fDiv]
    congr 1; ext γ; exact hterm_split γ
  have hterm_eq2 (γ : ℕ) :
      totientTailTerm a (p * b) s γ =
        (p : ℂ) * totientTailTerm a b s γ - totientTailTerm (p * a) b s γ := by
    dsimp [totientTailTerm]
    by_cases hγ : 0 < γ ∧ Nat.Coprime a γ
    · by_cases hpd : p ∣ γ
      · have hnotpa : ¬ (0 < γ ∧ Nat.Coprime (p * a) γ) := by
          rintro ⟨_, hc⟩
          exact hp.not_dvd_one (hc.coprime_mul_right.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpd)
        have htot : ((p * b) * γ).totient = p * (b * γ).totient := by
          rw [mul_assoc, Nat.totient_mul_of_dvd (dvd_mul_of_dvd_right hpd b)]
        simp only [eq_true hγ, eq_false hnotpa, ↓reduceIte, sub_zero]
        rw [htot, Nat.cast_mul, mul_assoc]
      · have hcop_p : Nat.Coprime p γ := hp.coprime_iff_not_dvd.mpr hpd
        have hpa_ok : 0 < γ ∧ Nat.Coprime (p * a) γ := ⟨hγ.1, hcop_p.mul_left hγ.2⟩
        have hndvd_bg : ¬ p ∣ b * γ := fun hd ↦ (hp.dvd_mul.mp hd).elim hpb hpd
        have htot : ((p * b) * γ).totient = (p - 1) * (b * γ).totient := by
          rw [mul_assoc, Nat.totient_mul_of_prime_of_not_dvd hp hndvd_bg]
        simp only [eq_true hγ, eq_true hpa_ok, ↓reduceIte, htot, Nat.cast_mul,
          Nat.cast_sub hp.one_lt.le, Nat.cast_one]
        ring
    · have hnotpa : ¬ (0 < γ ∧ Nat.Coprime (p * a) γ) := fun h ↦
        hγ ⟨h.1, h.2.coprime_mul_left⟩
      simp only [eq_false hγ, eq_false hnotpa, ↓reduceIte, mul_zero, sub_self]
  have heq2 : totientTailSum a (p * b) s =
      (p : ℂ) * totientTailSum a b s - totientTailSum (p * a) b s := by
    rw [totientTailSum, totientTailSum, totientTailSum, ← tsum_mul_left,
      ← (hsum_ab.mul_left (p : ℂ)).tsum_sub hsum_pab]
    congr 1; ext γ; exact hterm_eq2 γ
  have hpow_shift : (p : ℂ) ^ (-2 * s) * (p : ℂ) = (p : ℂ) ^ (1 - 2 * s) := by
    rw [show (1 - 2 * s : ℂ) = -2 * s + 1 by ring, Complex.cpow_add _ _ hpC, Complex.cpow_one]
  refine ⟨?_, ?_⟩
  · linear_combination -heq1 - (p : ℂ) ^ (-2 * s) * heq2 - totientTailSum a b s * hpow_shift
  · linear_combination heq1 + heq2

private noncomputable def squarefreeTailSum (Q : ℕ) (s : ℂ) : ℂ :=
  ∑ e ∈ Q.divisors, ((Q / e : ℕ) : ℂ) ^ (-2 * s) * (e : ℂ) ^ (-s) *
    totientTailSum e (Q / e) s

private lemma divisors_prime_mul {p Q' : ℕ} (hp : p.Prime) (hQ' : 0 < Q') (hpQ' : ¬ p ∣ Q') :
    (p * Q').divisors = Q'.divisors ∪ Q'.divisors.image (fun e ↦ p * e) ∧
      Disjoint Q'.divisors (Q'.divisors.image (fun e ↦ p * e)) := by
  have hpQ'_pos : 0 < p * Q' := Nat.mul_pos hp.pos hQ'
  refine ⟨?_, ?_⟩
  · ext d
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, hpQ'_pos.ne', hQ'.ne',
      ne_eq, not_false_eq_true, and_true]
    constructor
    · intro hd
      by_cases hpd : p ∣ d
      · right
        obtain ⟨e, rfl⟩ := hpd
        exact ⟨e, (Nat.mul_dvd_mul_iff_left hp.pos).mp hd, rfl⟩
      · left
        exact (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd
    · rintro (hd | ⟨e, he, rfl⟩)
      · exact dvd_mul_of_dvd_right hd p
      · exact mul_dvd_mul_left p he
  · rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [Nat.mem_divisors, Finset.mem_image] at hd1 hd2
    rcases hd2 with ⟨e, _, rfl⟩
    exact hpQ' (dvd_trans (dvd_mul_right p e) hd1.1)

private lemma squarefreeTailSum_eq {Q : ℕ} (hQ : 0 < Q) (hQsq : Squarefree Q)
    {s : ℂ} (hs : 1 < s.re) :
    squarefreeTailSum Q s =
      (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ (1 - s) + 1) / ((p : ℂ) ^ s + 1)) *
        (riemannZeta (2 * s - 1) / riemannZeta (2 * s)) := by
  induction Q using Nat.strongRecOn with
  | ind Q ih =>
    by_cases hQ1 : Q = 1
    · subst hQ1
      simp [squarefreeTailSum, totientTailSum_one_one hs]
    · obtain ⟨p, hp, hpQ⟩ := Nat.exists_prime_and_dvd hQ1
      obtain ⟨Q', rfl⟩ := hpQ
      have hQ'_pos : 0 < Q' := Nat.pos_of_mul_pos_left hQ
      have hQ'_lt : Q' < p * Q' := lt_mul_of_one_lt_left hQ'_pos hp.one_lt
      have hQ'_sq : Squarefree Q' := hQsq.squarefree_of_dvd (dvd_mul_left Q' p)
      have hpQ' : ¬ p ∣ Q' := fun hd ↦ by
        have hsq : p * p ∣ p * Q' := mul_dvd_mul_left p hd
        exact hp.not_isUnit (hQsq p hsq)
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have h1sub_ne : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
        intro h0
        have heq : (p : ℂ) ^ (-s) = 1 := sub_eq_zero.mp h0 |>.symm
        have hnorm : ‖(p : ℂ) ^ (-s)‖ = 1 := by rw [heq, norm_one]
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos,
          Complex.neg_re] at hnorm
        have hlt : (p : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast hp.one_lt) (by linarith)
        linarith
      have h1add_ne : 1 + (p : ℂ) ^ (-s) ≠ 0 := by
        intro h0
        have heq : (p : ℂ) ^ (-s) = -1 := eq_neg_of_add_eq_zero_right h0
        have hnorm : ‖(p : ℂ) ^ (-s)‖ = 1 := by rw [heq, norm_neg, norm_one]
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos,
          Complex.neg_re] at hnorm
        have hlt : (p : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast hp.one_lt) (by linarith)
        linarith
      have h2s_ne : 1 - (p : ℂ) ^ (-2 * s) ≠ 0 := by
        have hfac : 1 - (p : ℂ) ^ (-2 * s) = (1 - (p : ℂ) ^ (-s)) * (1 + (p : ℂ) ^ (-s)) := by
          have hsqp : (p : ℂ) ^ (-2 * s) = (p : ℂ) ^ (-s) * (p : ℂ) ^ (-s) := by
            rw [← Complex.cpow_add _ _ hpC]; congr 1; ring
          rw [hsqp]; ring
        rw [hfac]
        exact mul_ne_zero h1sub_ne h1add_ne
      have hps_add_ne : (p : ℂ) ^ s + 1 ≠ 0 := by
        intro h0
        have heq : (p : ℂ) ^ s = -1 := eq_neg_of_add_eq_zero_left h0
        have hnorm : ‖(p : ℂ) ^ s‖ = 1 := by rw [heq, norm_neg, norm_one]
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos] at hnorm
        have hgt : 1 < (p : ℝ) ^ s.re :=
          Real.one_lt_rpow (by exact_mod_cast hp.one_lt) (by linarith)
        linarith
      obtain ⟨hdiv, hdisj⟩ := divisors_prime_mul hp hQ'_pos hpQ'
      have hstep : squarefreeTailSum (p * Q') s =
          (((p : ℂ) ^ (1 - s) + 1) / ((p : ℂ) ^ s + 1)) * squarefreeTailSum Q' s := by
        rw [squarefreeTailSum, hdiv, Finset.sum_union hdisj,
          Finset.sum_image (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h),
          ← Finset.sum_add_distrib, squarefreeTailSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have he_dvd : e ∣ Q' := Nat.dvd_of_mem_divisors he
        have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hQ'_pos
        have hQ'e_pos : 0 < Q' / e := Nat.div_pos (Nat.le_of_dvd hQ'_pos he_dvd) he_pos
        have hpe : ¬ p ∣ e := fun hd ↦ hpQ' (dvd_trans hd he_dvd)
        have hpQe : ¬ p ∣ Q' / e := fun hd ↦ hpQ' (dvd_trans hd (Nat.div_dvd_of_dvd he_dvd))
        obtain ⟨hsplit1, hsplit2⟩ := totientTailSum_split_prime hp hpe hpQe hs
        have hdiv1 : p * Q' / e = p * (Q' / e) := Nat.mul_div_assoc p he_dvd
        have hdiv2 : p * Q' / (p * e) = Q' / e := Nat.mul_div_mul_left Q' e hp.pos
        rw [hdiv1, hdiv2]
        have hT1 : totientTailSum (p * e) (Q' / e) s =
            ((1 - (p : ℂ) ^ (1 - 2 * s)) / (1 - (p : ℂ) ^ (-2 * s))) *
              totientTailSum e (Q' / e) s := by
          rw [div_mul_eq_mul_div, eq_div_iff h2s_ne, mul_comm]; exact hsplit1
        have hT2 : totientTailSum e (p * (Q' / e)) s =
            (((p : ℂ) - 1) / (1 - (p : ℂ) ^ (-2 * s))) * totientTailSum e (Q' / e) s := by
          rw [div_mul_eq_mul_div, eq_div_iff h2s_ne, mul_comm]; exact hsplit2
        rw [hT1, hT2]
        have hpow_Qe : ((p * (Q' / e) : ℕ) : ℂ) ^ (-2 * s) =
            (p : ℂ) ^ (-2 * s) * ((Q' / e : ℕ) : ℂ) ^ (-2 * s) := by
          rw [Nat.cast_mul,
            show ((p : ℂ) * ((Q' / e : ℕ) : ℂ)) = (((p : ℝ) * ((Q' / e : ℕ) : ℝ) : ℝ) : ℂ) by
              push_cast; rfl,
            ofReal_mul_cpow hp_pos (Nat.cast_pos.mpr hQ'e_pos)]
          simp
        have hpow_pe : ((p * e : ℕ) : ℂ) ^ (-s) = (p : ℂ) ^ (-s) * (e : ℂ) ^ (-s) := by
          rw [Nat.cast_mul,
            show ((p : ℂ) * (e : ℂ)) = (((p : ℝ) * (e : ℝ) : ℝ) : ℂ) by push_cast; rfl,
            ofReal_mul_cpow hp_pos (Nat.cast_pos.mpr he_pos)]
          simp
        rw [hpow_Qe, hpow_pe]
        have hcoeff :
            (p : ℂ) ^ (-2 * s) * (((p : ℂ) - 1) / (1 - (p : ℂ) ^ (-2 * s))) +
              (p : ℂ) ^ (-s) * ((1 - (p : ℂ) ^ (1 - 2 * s)) / (1 - (p : ℂ) ^ (-2 * s))) =
            ((p : ℂ) ^ (1 - s) + 1) / ((p : ℂ) ^ s + 1) := by
          have hp_neg2s : (p : ℂ) ^ (-2 * s) = (p : ℂ) ^ (-s) * (p : ℂ) ^ (-s) := by
            rw [← Complex.cpow_add _ _ hpC]; congr 1; ring
          have hp_1m2s : (p : ℂ) ^ (1 - 2 * s) = (p : ℂ) * (p : ℂ) ^ (-s) * (p : ℂ) ^ (-s) := by
            rw [show (1 - 2 * s : ℂ) = 1 + (-s) + (-s) by ring, Complex.cpow_add _ _ hpC,
              Complex.cpow_add _ _ hpC, Complex.cpow_one]
          have hp_1ms : (p : ℂ) ^ (1 - s) = (p : ℂ) * (p : ℂ) ^ (-s) := by
            rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add _ _ hpC, Complex.cpow_one]
          have hp_s_inv : (p : ℂ) ^ s * (p : ℂ) ^ (-s) = 1 := by
            rw [← Complex.cpow_add _ _ hpC, add_neg_cancel, Complex.cpow_zero]
          rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_div_iff h2s_ne hps_add_ne,
            hp_neg2s, hp_1m2s, hp_1ms]
          linear_combination
            ((1 - (p : ℂ) ^ (-s)) * ((p : ℂ) * (p : ℂ) ^ (-s) + 1)) * hp_s_inv
        calc (p : ℂ) ^ (-2 * s) * ((Q' / e : ℕ) : ℂ) ^ (-2 * s) * (e : ℂ) ^ (-s) *
                ((((p : ℂ) - 1) / (1 - (p : ℂ) ^ (-2 * s))) * totientTailSum e (Q' / e) s) +
              ((Q' / e : ℕ) : ℂ) ^ (-2 * s) * ((p : ℂ) ^ (-s) * (e : ℂ) ^ (-s)) *
                (((1 - (p : ℂ) ^ (1 - 2 * s)) / (1 - (p : ℂ) ^ (-2 * s))) *
                  totientTailSum e (Q' / e) s)
            = ((p : ℂ) ^ (-2 * s) * (((p : ℂ) - 1) / (1 - (p : ℂ) ^ (-2 * s))) +
                (p : ℂ) ^ (-s) * ((1 - (p : ℂ) ^ (1 - 2 * s)) / (1 - (p : ℂ) ^ (-2 * s)))) *
                (((Q' / e : ℕ) : ℂ) ^ (-2 * s) * (e : ℂ) ^ (-s) * totientTailSum e (Q' / e) s) :=
              by ring
          _ = ((p : ℂ) ^ (1 - s) + 1) / ((p : ℂ) ^ s + 1) *
                (((Q' / e : ℕ) : ℂ) ^ (-2 * s) * (e : ℂ) ^ (-s) * totientTailSum e (Q' / e) s) :=
              by rw [hcoeff]
      have hpf : (p * Q').primeFactors = insert p Q'.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero hQ'_pos.ne', hp.primeFactors]
        simp
      have hp_not_mem : p ∉ Q'.primeFactors := fun hmem ↦ hpQ' (Nat.dvd_of_mem_primeFactors hmem)
      rw [hstep, ih Q' hQ'_lt hQ'_pos hQ'_sq, hpf, Finset.prod_insert hp_not_mem, mul_assoc]

/-- Exact evaluation and absolute convergence of `bottomRowDirichletSeries Γ s` on
$\{\mathrm{Re}(s) > 1\}$ for a cofinite one-cusp congruence group of level $N = h^2 Q$. -/
theorem bottomRowDirichletSeries_congruence_oneCusp {N h Q : ℕ} {Γ : Subgroup (GL (Fin 2) ℝ)}
    (hΓ : IsCofiniteOneCuspGroup Γ) (hcong : IsBetweenGamma0AndNormalizer N Γ)
    (hh : 0 < h) (hh24 : h ∣ 24) (hQ : 0 < Q) (hQsq : Squarefree Q) (hN : N = h ^ 2 * Q)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun c : {x : ℝ // 0 < x ∧ bottomRowCount Γ x ≠ 0} ↦
      ‖bottomRowDirichletTerm Γ s c‖) ∧
    bottomRowDirichletSeries Γ s =
      (h : ℂ) ^ (1 - 2 * s) *
        (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ (1 - s) + 1) / ((p : ℂ) ^ s + 1)) *
        (riemannZeta (2 * s - 1) / riemannZeta (2 * s)) := by
  let eEquiv := bottomParamEquiv hΓ hcong hh hh24 hQ hQsq hN
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hhC : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  have hterm_eq (p : BottomParam Q) :
      bottomRowDirichletTerm Γ s (eEquiv p) =
        (h : ℂ) ^ (1 - 2 * s) * ((Q / p.val.1 : ℕ) : ℂ) ^ (-2 * s) * (p.val.1 : ℂ) ^ (-s) *
          totientTailTerm p.val.1 (Q / p.val.1) s p.val.2 := by
    rcases p with ⟨⟨e, γ⟩, he_dvd, hγ_pos, hcop⟩
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hQ
    have hQe_pos : 0 < Q / e := Nat.div_pos (Nat.le_of_dvd hQ he_dvd) he_pos
    have hsq_pos : (0 : ℝ) < Real.sqrt e := Real.sqrt_pos.mpr (Nat.cast_pos.mpr he_pos)
    have hγR_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ_pos
    have hQeR_pos : (0 : ℝ) < ((Q / e : ℕ) : ℝ) := Nat.cast_pos.mpr hQe_pos
    have hcnt : bottomRowCount Γ (bottomC h Q ⟨(e, γ), he_dvd, hγ_pos, hcop⟩) =
        h * ((Q / e) * γ).totient := by
      rw [bottomRowCount_eq_normSL hΓ hcong hh hh24 hQ hQsq hN, hN,
        bottomRowCount_normSL_bottomC hh hh24 hQ hQsq]
    have hcpow : ((bottomC h Q ⟨(e, γ), he_dvd, hγ_pos, hcop⟩ : ℝ) : ℂ) ^ (-2 * s) =
        (h : ℂ) ^ (-2 * s) * ((Q / e : ℕ) : ℂ) ^ (-2 * s) * (e : ℂ) ^ (-s) *
          (γ : ℂ) ^ (-2 * s) := by
      dsimp [bottomC]
      rw [ofReal_mul_cpow (by positivity) hγR_pos,
        ofReal_mul_cpow (by positivity) hsq_pos,
        ofReal_mul_cpow hh_pos hQeR_pos,
        ofReal_sqrt_cpow_neg_two (Nat.cast_pos.mpr he_pos) s]
      simp
    have hh_shift : (h : ℂ) * (h : ℂ) ^ (-2 * s) = (h : ℂ) ^ (1 - 2 * s) := by
      rw [show (1 - 2 * s : ℂ) = 1 + (-2 * s) by ring, Complex.cpow_add _ _ hhC, Complex.cpow_one]
    have heq : (eEquiv ⟨(e, γ), he_dvd, hγ_pos, hcop⟩ : ℝ) =
        bottomC h Q ⟨(e, γ), he_dvd, hγ_pos, hcop⟩ := rfl
    rw [bottomRowDirichletTerm_def, heq, hcnt, Nat.cast_mul, hcpow]
    dsimp [totientTailTerm]
    have hcond : 0 < γ ∧ Nat.Coprime e γ := ⟨hγ_pos, hcop⟩
    simp only [eq_true hcond, ↓reduceIte]
    calc (h : ℂ) * (((Q / e) * γ).totient : ℂ) *
          ((h : ℂ) ^ (-2 * s) * ((Q / e : ℕ) : ℂ) ^ (-2 * s) * (e : ℂ) ^ (-s) *
            (γ : ℂ) ^ (-2 * s))
        = ((h : ℂ) * (h : ℂ) ^ (-2 * s)) * ((Q / e : ℕ) : ℂ) ^ (-2 * s) * (e : ℂ) ^ (-s) *
            ((((Q / e) * γ).totient : ℂ) * (γ : ℂ) ^ (-2 * s)) := by ring
      _ = (h : ℂ) ^ (1 - 2 * s) * ((Q / e : ℕ) : ℂ) ^ (-2 * s) * (e : ℂ) ^ (-s) *
            ((((Q / e) * γ).totient : ℂ) * (γ : ℂ) ^ (-2 * s)) := by rw [hh_shift]
  let gMap : Q.divisors × ℕ → ℂ := fun q ↦
    (h : ℂ) ^ (1 - 2 * s) * ((Q / q.1.val : ℕ) : ℂ) ^ (-2 * s) * (q.1.val : ℂ) ^ (-s) *
      totientTailTerm q.1.val (Q / q.1.val) s q.2
  have hsum_norm_gMap : Summable (fun q : Q.divisors × ℕ ↦ ‖gMap q‖) := by
    refine (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun d ↦ ?_, ?_⟩
    · have h1 := (summable_norm_totientTailTerm d.val (Q / d.val) hs).mul_left
        ‖(h : ℂ) ^ (1 - 2 * s) * ((Q / d.val : ℕ) : ℂ) ^ (-2 * s) * (d.val : ℂ) ^ (-s)‖
      refine h1.congr fun γ ↦ ?_
      simp only [gMap, norm_mul]
    · exact (hasSum_fintype _).summable
  let emb : BottomParam Q → Q.divisors × ℕ := fun p ↦
    (⟨p.val.1, Nat.mem_divisors.mpr ⟨p.property.1, hQ.ne'⟩⟩, p.val.2)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨⟨e₁, γ₁⟩, _, _, _⟩ ⟨⟨e₂, γ₂⟩, _, _, _⟩ hEq
    have h1 : e₁ = e₂ := congrArg (fun x : Q.divisors × ℕ ↦ x.1.val) hEq
    have h2 : γ₁ = γ₂ := congrArg (fun x : Q.divisors × ℕ ↦ x.2) hEq
    exact Subtype.ext (Prod.ext h1 h2)
  have hsupp_gMap : Function.support gMap ⊆ Set.range emb := by
    rintro ⟨⟨e, he⟩, γ⟩ hne
    dsimp [gMap, totientTailTerm] at hne
    by_cases hcond : 0 < γ ∧ Nat.Coprime e γ
    · exact ⟨⟨(e, γ), Nat.dvd_of_mem_divisors he, hcond.1, hcond.2⟩, rfl⟩
    · simp [hcond] at hne
  have hsum_norm_param : Summable (fun p : BottomParam Q ↦
      ‖bottomRowDirichletTerm Γ s (eEquiv p)‖) := by
    have heq : (fun p : BottomParam Q ↦ ‖bottomRowDirichletTerm Γ s (eEquiv p)‖) =
        (fun q : Q.divisors × ℕ ↦ ‖gMap q‖) ∘ emb := by
      ext p; simp [hterm_eq p, gMap, emb]
    rw [heq]
    exact hsum_norm_gMap.comp_injective hemb_inj
  refine ⟨eEquiv.summable_iff.mp hsum_norm_param, ?_⟩
  rw [bottomRowDirichletSeries_def, ← eEquiv.tsum_eq]
  have htsum_eq : ∑' p : BottomParam Q, bottomRowDirichletTerm Γ s (eEquiv p) =
      ∑' q : Q.divisors × ℕ, gMap q := by
    rw [← hemb_inj.tsum_eq hsupp_gMap]
    congr 1; ext p; exact hterm_eq p
  rw [htsum_eq, hsum_norm_gMap.of_norm.tsum_prod, tsum_fintype]
  have hcoe : (∑ b : Q.divisors, ∑' γ : ℕ, gMap (b, γ)) =
      ∑ e ∈ Q.divisors, ∑' γ : ℕ,
        (h : ℂ) ^ (1 - 2 * s) * ((Q / e : ℕ) : ℂ) ^ (-2 * s) * (e : ℂ) ^ (-s) *
          totientTailTerm e (Q / e) s γ := by
    rw [← Finset.sum_coe_sort Q.divisors]
  have hinner : (∑ e ∈ Q.divisors,
      ∑' γ : ℕ, (h : ℂ) ^ (1 - 2 * s) * ((Q / e : ℕ) : ℂ) ^ (-2 * s) * (e : ℂ) ^ (-s) *
        totientTailTerm e (Q / e) s γ) =
      (h : ℂ) ^ (1 - 2 * s) * squarefreeTailSum Q s := by
    rw [squarefreeTailSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [tsum_mul_left, totientTailSum]; ring
  rw [hcoe, hinner, squarefreeTailSum_eq hQ hQsq hs, mul_assoc]

end CongruenceBottomRowHelpers

end AutomorphicForm
