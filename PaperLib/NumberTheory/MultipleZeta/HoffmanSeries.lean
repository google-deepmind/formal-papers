module

public import PaperLib.NumberTheory.MultipleZeta.FiniteDoubleShuffle
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Formal Power-Series Hoffman Algebra and IKZ Automorphisms

This module builds on `PaperLib.NumberTheory.MultipleZeta.HoffmanAlgebra` and
`PaperLib.NumberTheory.MultipleZeta.FiniteDoubleShuffle` to establish:
1. The **formal power-series algebra** $\mathfrak{H}[[t]]$ with coefficientwise shuffle, stuffle,
   signed reversal, and evaluation (`MultipleZeta.seriesShuffle`, `MultipleZeta.seriesStuffle`,
   `MultipleZeta.seriesSignedRev`, `MultipleZeta.seriesEval`), together with power-series finite
   multiple zeta stuffle and shuffle identities in $\mathcal{A}[[t]]$.
2. **$t$-fixing endomorphisms and the Ihara--Kaneko--Zagier (IKZ) automorphisms**
   $\Phi_{ct}^{\mathrm{sh}}, \Phi_{ct}^* : \mathfrak{H}[[t]] \xrightarrow{\sim}
   \mathfrak{H}[[t]]$ (`MultipleZeta.hoffmanSeriesEnd`, `MultipleZeta.ikzShuffleEquiv`,
   `MultipleZeta.ikzStuffleEquiv`) together with the canonical IKZ identities
   $F \mathbin{\mathrm{sh}} (1 \mp yt)^{-1} = \Phi_{\pm t}^{\mathrm{sh}}(F) (1 \mp yt)^{-1}$ and
   $F * (1 \mp yt)^{-1} = \Phi_{\pm t}^*(F) (1 \mp yt)^{-1}$.

## Main declarations

- `MultipleZeta.seriesBilinearLift`, `MultipleZeta.seriesShuffle`, `MultipleZeta.seriesStuffle`,
  `MultipleZeta.seriesSignedRev`, `MultipleZeta.seriesEval`:
  coefficientwise extensions of Hoffman operations to $\mathfrak{H}[[t]]$.
- `MultipleZeta.seriesEval_finiteMultipleZeta_stuffle`,
  `MultipleZeta.seriesEval_finiteMultipleZeta_shuffle`:
  power-series finite multiple zeta stuffle and shuffle identities in $\mathcal{A}[[t]]$.
- `MultipleZeta.hoffmanLetterAlgHom`, `MultipleZeta.hoffmanSeriesEnd`,
  `MultipleZeta.invOneSubYT`, `MultipleZeta.ikzShuffleEquiv`, `MultipleZeta.ikzStuffleEquiv`:
  $t$-fixing endomorphisms, $(1 - c y t)^{-1}$, and the IKZ automorphisms
  $\Phi_{ct}^{\mathrm{sh}}$ and $\Phi_{ct}^*$.
- `MultipleZeta.seriesShuffle_invOneSubYT`, `MultipleZeta.seriesShuffle_inv_one_sub_yt`,
  `MultipleZeta.seriesShuffle_inv_one_add_yt`, `MultipleZeta.seriesStuffle_invOneSubYT`,
  `MultipleZeta.seriesStuffle_inv_one_sub_yt`, `MultipleZeta.seriesStuffle_inv_one_add_yt`:
  IKZ shuffle and stuffle multiplication identities for $(1 - c y t)^{-1}$ and $(1 \mp yt)^{-1}$.
-/

public section

namespace MultipleZeta

/-! ### Section 1: Power-Series Extensions on $\mathfrak{H}[[t]]$ -/

private lemma sum_antidiag_assoc {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → ℕ → M) :
    (∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1, f q.1 q.2 p.2) =
      ∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2, f p.1 r.1 r.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨⟨k, j⟩, ⟨a, b⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
    exact ⟨by omega, trivial⟩
  · rintro ⟨⟨k₁, j₁⟩, ⟨a₁, b₁⟩⟩ hx₁ ⟨⟨k₂, j₂⟩, ⟨a₂, b₂⟩⟩ hx₂ heq
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx₁ hx₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
    rcases heq with ⟨⟨rfl, _⟩, rfl, rfl⟩
    have hk : k₁ = k₂ := by omega
    subst hk; rfl
  · rintro ⟨⟨a, m⟩, ⟨b, j⟩⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
    refine ⟨⟨(a + b, j), (a, b)⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_antidiagonal]
      exact ⟨by omega, trivial⟩
    · dsimp only; have hm : b + j = m := hy.2; subst hm; rfl
  · intro _ _; rfl

private lemma powerSeries_C_smul (c : ℚ) (x : HoffmanAlgebra) :
    PowerSeries.C (c • x) = c • PowerSeries.C x := by
  rw [Algebra.smul_def, PowerSeries.C.map_mul, ← PowerSeries.algebraMap_apply, ← Algebra.smul_def]

/-- Coefficientwise extension of a $\mathbb{Q}$-bilinear map on `HoffmanAlgebra` to formal power
series `PowerSeries HoffmanAlgebra`. -/
noncomputable def seriesBilinearLift
    (B : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra) :
    PowerSeries HoffmanAlgebra →ₗ[ℚ] PowerSeries HoffmanAlgebra →ₗ[ℚ]
      PowerSeries HoffmanAlgebra where
  toFun F :=
    { toFun G := PowerSeries.mk fun n ↦ ∑ p ∈ Finset.antidiagonal n, B (F.coeff p.1) (G.coeff p.2)
      map_add' G₁ G₂ := by
        apply PowerSeries.ext; intro n; simp [map_add, Finset.sum_add_distrib]
      map_smul' c G := by
        apply PowerSeries.ext; intro n; simp [map_smul, Finset.smul_sum] }
  map_add' F₁ F₂ := by
    ext1 G; apply PowerSeries.ext; intro n; simp [Finset.sum_add_distrib]
  map_smul' c F := by
    ext1 G; apply PowerSeries.ext; intro n; simp [Finset.smul_sum]

@[simp, grind =]
lemma coeff_seriesBilinearLift
    (B : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra)
    (F G : PowerSeries HoffmanAlgebra) (n : ℕ) :
    (seriesBilinearLift B F G).coeff n =
      ∑ p ∈ Finset.antidiagonal n, B (F.coeff p.1) (G.coeff p.2) :=
  PowerSeries.coeff_mk n (fun m ↦ ∑ p ∈ Finset.antidiagonal m, B (F.coeff p.1) (G.coeff p.2))

/-- Extension of the shuffle product $\mathrm{sh}$ to formal power series $\mathfrak{H}[[t]]$. -/
@[expose] noncomputable def seriesShuffle :
    PowerSeries HoffmanAlgebra →ₗ[ℚ] PowerSeries HoffmanAlgebra →ₗ[ℚ]
      PowerSeries HoffmanAlgebra :=
  seriesBilinearLift hoffmanShuffle

/-- Extension of the harmonic stuffle product $*$ to formal power series $\mathfrak{H}[[t]]$. -/
@[expose] noncomputable def seriesStuffle :
    PowerSeries HoffmanAlgebra →ₗ[ℚ] PowerSeries HoffmanAlgebra →ₗ[ℚ]
      PowerSeries HoffmanAlgebra :=
  seriesBilinearLift hoffmanStuffle

@[simp, grind =]
lemma coeff_seriesShuffle (F G : PowerSeries HoffmanAlgebra) (n : ℕ) :
    (seriesShuffle F G).coeff n =
      ∑ p ∈ Finset.antidiagonal n, hoffmanShuffle (F.coeff p.1) (G.coeff p.2) :=
  coeff_seriesBilinearLift hoffmanShuffle F G n

@[simp, grind =]
lemma coeff_seriesStuffle (F G : PowerSeries HoffmanAlgebra) (n : ℕ) :
    (seriesStuffle F G).coeff n =
      ∑ p ∈ Finset.antidiagonal n, hoffmanStuffle (F.coeff p.1) (G.coeff p.2) :=
  coeff_seriesBilinearLift hoffmanStuffle F G n

/-- Coefficientwise extension of signed reversal $\rho$ to $\mathfrak{H}[[t]]$. -/
noncomputable def seriesSignedRev :
    PowerSeries HoffmanAlgebra →ₗ[ℚ] PowerSeries HoffmanAlgebra where
  toFun F := PowerSeries.mk fun n ↦ hoffmanSignedRev (F.coeff n)
  map_add' F G := by apply PowerSeries.ext; intro n; simp
  map_smul' c F := by apply PowerSeries.ext; intro n; simp

@[simp, grind =]
lemma coeff_seriesSignedRev (F : PowerSeries HoffmanAlgebra) (n : ℕ) :
    (seriesSignedRev F).coeff n = hoffmanSignedRev (F.coeff n) :=
  PowerSeries.coeff_mk n (fun m ↦ hoffmanSignedRev (F.coeff m))

/-- Coefficientwise extension of `hoffmanEval F` to formal power series
$\mathfrak{H}[[t]] \to V[[t]]$ for any ring $V$ equipped with a $\mathbb{Q}$-module structure. -/
noncomputable def seriesEval {V : Type*} [Ring V] [Module ℚ V] (F : List ℕ → V) :
    PowerSeries HoffmanAlgebra →ₗ[ℚ] PowerSeries V where
  toFun G := PowerSeries.mk fun n ↦ hoffmanEval F (G.coeff n)
  map_add' G₁ G₂ := by apply PowerSeries.ext; intro n; simp
  map_smul' c G := by apply PowerSeries.ext; intro n; simp

@[simp, grind =]
lemma coeff_seriesEval {V : Type*} [Ring V] [Module ℚ V] (F : List ℕ → V)
    (G : PowerSeries HoffmanAlgebra) (n : ℕ) :
    (seriesEval F G).coeff n = hoffmanEval F (G.coeff n) :=
  PowerSeries.coeff_mk n (fun m ↦ hoffmanEval F (G.coeff m))

/-- Commutativity of the power-series shuffle product on $\mathfrak{H}[[t]]$. -/
theorem seriesShuffle_comm (F G : PowerSeries HoffmanAlgebra) :
    seriesShuffle F G = seriesShuffle G F := by
  apply PowerSeries.ext; intro n
  simp only [coeff_seriesShuffle]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun p _ ↦ hoffmanShuffle_comm _ _

/-- Commutativity of the power-series harmonic stuffle product on $\mathfrak{H}[[t]]$. -/
theorem seriesStuffle_comm (F G : PowerSeries HoffmanAlgebra) :
    seriesStuffle F G = seriesStuffle G F := by
  apply PowerSeries.ext; intro n
  simp only [coeff_seriesStuffle]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun p _ ↦ hoffmanStuffle_comm _ _

/-- Associativity of the power-series shuffle product on $\mathfrak{H}[[t]]$. -/
theorem seriesShuffle_assoc (F G H : PowerSeries HoffmanAlgebra) :
    seriesShuffle (seriesShuffle F G) H = seriesShuffle F (seriesShuffle G H) := by
  apply PowerSeries.ext; intro n
  simp only [coeff_seriesShuffle, map_sum, LinearMap.sum_apply]
  rw [sum_antidiag_assoc n fun a b c ↦
      hoffmanShuffle (hoffmanShuffle (F.coeff a) (G.coeff b)) (H.coeff c)]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ hoffmanShuffle_assoc _ _ _

/-- Associativity of the power-series harmonic stuffle product on $\mathfrak{H}[[t]]$. -/
theorem seriesStuffle_assoc (F G H : PowerSeries HoffmanAlgebra) :
    seriesStuffle (seriesStuffle F G) H = seriesStuffle F (seriesStuffle G H) := by
  apply PowerSeries.ext; intro n
  simp only [coeff_seriesStuffle, map_sum, LinearMap.sum_apply]
  rw [sum_antidiag_assoc n fun a b c ↦
      hoffmanStuffle (hoffmanStuffle (F.coeff a) (G.coeff b)) (H.coeff c)]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ hoffmanStuffle_assoc _ _ _

@[simp] lemma seriesShuffle_one_left (F : PowerSeries HoffmanAlgebra) : seriesShuffle 1 F = F := by
  apply PowerSeries.ext; intro n
  rw [coeff_seriesShuffle, Finset.sum_eq_single (0, n)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    have hi : i ≠ 0 := fun h0 ↦ hne <| by
      subst h0; rw [Finset.mem_antidiagonal, zero_add] at hij; exact Prod.ext rfl hij
    simp [hi]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) h

@[simp] lemma seriesShuffle_one_right (F : PowerSeries HoffmanAlgebra) : seriesShuffle F 1 = F := by
  rw [seriesShuffle_comm, seriesShuffle_one_left]

lemma seriesStuffle_one_left {F : PowerSeries HoffmanAlgebra}
    (hF : ∀ n, F.coeff n ∈ HoffmanOne) : seriesStuffle 1 F = F := by
  apply PowerSeries.ext; intro n
  rw [coeff_seriesStuffle, Finset.sum_eq_single (0, n)]
  · simp [hoffmanStuffle_one_left (hF n)]
  · rintro ⟨i, j⟩ hij hne
    have hi : i ≠ 0 := fun h0 ↦ hne <| by
      subst h0; rw [Finset.mem_antidiagonal, zero_add] at hij; exact Prod.ext rfl hij
    simp [hi]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) h

lemma seriesStuffle_one_right {F : PowerSeries HoffmanAlgebra}
    (hF : ∀ n, F.coeff n ∈ HoffmanOne) : seriesStuffle F 1 = F := by
  rw [seriesStuffle_comm, seriesStuffle_one_left hF]

lemma seriesShuffle_mul_X_left (F G : PowerSeries HoffmanAlgebra) :
    seriesShuffle (F * PowerSeries.X) G = seriesShuffle F G * PowerSeries.X := by
  apply PowerSeries.ext; intro n; cases n with
  | zero => simp [coeff_seriesShuffle]
  | succ n =>
    simp only [coeff_seriesShuffle, PowerSeries.coeff_succ_mul_X]
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [PowerSeries.coeff_zero_mul_X, map_zero, LinearMap.zero_apply, zero_add,
      PowerSeries.coeff_succ_mul_X]

lemma seriesStuffle_mul_X_left (F G : PowerSeries HoffmanAlgebra) :
    seriesStuffle (F * PowerSeries.X) G = seriesStuffle F G * PowerSeries.X := by
  apply PowerSeries.ext; intro n; cases n with
  | zero => simp [coeff_seriesStuffle]
  | succ n =>
    simp only [coeff_seriesStuffle, PowerSeries.coeff_succ_mul_X]
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [PowerSeries.coeff_zero_mul_X, map_zero, LinearMap.zero_apply, zero_add,
      PowerSeries.coeff_succ_mul_X]

/-- Power-series finite multiple zeta stuffle relation in $\mathcal{A}[[t]]$. -/
theorem seriesEval_finiteMultipleZeta_stuffle {F G : PowerSeries HoffmanAlgebra}
    (hF : ∀ n, F.coeff n ∈ HoffmanOne) (hG : ∀ n, G.coeff n ∈ HoffmanOne) :
    seriesEval finiteMultipleZetaList (seriesStuffle F G) =
      seriesEval finiteMultipleZetaList F * seriesEval finiteMultipleZetaList G := by
  apply PowerSeries.ext; intro n
  simp only [coeff_seriesEval, coeff_seriesStuffle, PowerSeries.coeff_mul, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ hoffmanEval_finiteMultipleZeta_stuffle (hF p.1) (hG p.2)

/-- Power-series finite multiple zeta shuffle relation in $\mathcal{A}[[t]]$. -/
theorem seriesEval_finiteMultipleZeta_shuffle {F G : PowerSeries HoffmanAlgebra}
    (hF : ∀ n, F.coeff n ∈ HoffmanOne) (hG : ∀ n, G.coeff n ∈ HoffmanOne) :
    seriesEval finiteMultipleZetaList (seriesShuffle F G) =
      seriesEval finiteMultipleZetaList (F * seriesSignedRev G) := by
  apply PowerSeries.ext; intro n
  simp only [coeff_seriesEval, coeff_seriesShuffle, PowerSeries.coeff_mul, map_sum,
    coeff_seriesSignedRev]
  exact Finset.sum_congr rfl fun p _ ↦ hoffmanEval_finiteMultipleZeta_shuffle (hF p.1) (hG p.2)

/-! ### Section 2: $t$-Fixing Endomorphisms on $\mathfrak{H}[[t]]$ -/

/-- $\mathbb{Q}$-algebra homomorphism $\mathfrak{H} \to \mathfrak{H}[[t]]$ sending
$x \mapsto f_x$ and $y \mapsto f_y$. -/
@[expose] noncomputable def hoffmanLetterAlgHom (fx fy : PowerSeries HoffmanAlgebra) :
    HoffmanAlgebra →ₐ[ℚ] PowerSeries HoffmanAlgebra :=
  MonoidAlgebra.lift ℚ (PowerSeries HoffmanAlgebra) HoffmanWord
    (FreeMonoid.lift fun a : HoffmanLetter ↦ match a with | .x => fx | .y => fy)

lemma hoffmanLetterAlgHom_x (fx fy : PowerSeries HoffmanAlgebra) :
    hoffmanLetterAlgHom fx fy hoffmanX = fx := by
  simp [hoffmanLetterAlgHom, hoffmanX_def]

lemma hoffmanLetterAlgHom_y (fx fy : PowerSeries HoffmanAlgebra) :
    hoffmanLetterAlgHom fx fy hoffmanY = fy := by
  simp [hoffmanLetterAlgHom, hoffmanY_def]

/-- Raw power-series map underlying `hoffmanSeriesEnd`. -/
private noncomputable def hoffmanSeriesEndFun (fx fy F : PowerSeries HoffmanAlgebra) :
    PowerSeries HoffmanAlgebra :=
  PowerSeries.mk fun n ↦
    ∑ p ∈ Finset.antidiagonal n, (hoffmanLetterAlgHom fx fy (F.coeff p.1)).coeff p.2

private lemma coeff_hoffmanSeriesEndFun (fx fy F : PowerSeries HoffmanAlgebra) (n : ℕ) :
    (hoffmanSeriesEndFun fx fy F).coeff n =
      ∑ p ∈ Finset.antidiagonal n, (hoffmanLetterAlgHom fx fy (F.coeff p.1)).coeff p.2 :=
  PowerSeries.coeff_mk n
    (fun m ↦ ∑ p ∈ Finset.antidiagonal m, (hoffmanLetterAlgHom fx fy (F.coeff p.1)).coeff p.2)

/-- The unique $t$-fixing continuous $\mathbb{Q}$-algebra endomorphism of $\mathfrak{H}[[t]]$
sending $x \mapsto f_x$, $y \mapsto f_y$, and $t \mapsto t$. -/
noncomputable def hoffmanSeriesEnd (fx fy : PowerSeries HoffmanAlgebra) :
    PowerSeries HoffmanAlgebra →ₐ[ℚ] PowerSeries HoffmanAlgebra where
  toFun := hoffmanSeriesEndFun fx fy
  map_one' := by
    apply PowerSeries.ext; intro n
    rw [coeff_hoffmanSeriesEndFun, Finset.sum_eq_single (0, n)]
    · simp
    · rintro ⟨i, j⟩ hij hne
      have hi : i ≠ 0 := fun h0 ↦ hne <| by
        subst h0; rw [Finset.mem_antidiagonal, zero_add] at hij; exact Prod.ext rfl hij
      simp [hi]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) h
  map_mul' F G := by
    apply PowerSeries.ext; intro n
    let φ := hoffmanLetterAlgHom fx fy
    let u (a m : ℕ) := (φ (F.coeff a)).coeff m
    let v (b m : ℕ) := (φ (G.coeff b)).coeff m
    rw [coeff_hoffmanSeriesEndFun, PowerSeries.coeff_mul]
    have hL : (∑ p ∈ Finset.antidiagonal n, (φ ((F * G).coeff p.1)).coeff p.2) =
        ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1,
          ∑ r ∈ Finset.antidiagonal p.2, u q.1 r.1 * v q.2 r.2 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [PowerSeries.coeff_mul, map_sum, map_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [map_mul, PowerSeries.coeff_mul]
    have hR : (∑ p ∈ Finset.antidiagonal n,
          (hoffmanSeriesEndFun fx fy F).coeff p.1 * (hoffmanSeriesEndFun fx fy G).coeff p.2) =
        ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1,
          ∑ r ∈ Finset.antidiagonal p.2, u q.1 q.2 * v r.1 r.2 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [coeff_hoffmanSeriesEndFun, coeff_hoffmanSeriesEndFun, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ ↦ Finset.mul_sum _ _ _
    rw [hR]
    change (∑ p ∈ Finset.antidiagonal n, (φ ((F * G).coeff p.1)).coeff p.2) = _
    rw [hL, sum_antidiag_assoc n fun a b c ↦ ∑ r ∈ Finset.antidiagonal c, u a r.1 * v b r.2]
    have hstep2 : (∑ p ∈ Finset.antidiagonal n, ∑ s ∈ Finset.antidiagonal p.2,
          ∑ r ∈ Finset.antidiagonal s.2, u p.1 r.1 * v s.1 r.2) =
        ∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2,
          ∑ s ∈ Finset.antidiagonal r.2, u p.1 r.1 * v s.1 s.2 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← sum_antidiag_assoc p.2 fun b c d ↦ u p.1 c * v b d]
      have hswap : (∑ q ∈ Finset.antidiagonal p.2, ∑ t ∈ Finset.antidiagonal q.1,
            u p.1 t.2 * v t.1 q.2) =
          ∑ q ∈ Finset.antidiagonal p.2, ∑ t ∈ Finset.antidiagonal q.1,
            u p.1 t.1 * v t.2 q.2 :=
        Finset.sum_congr rfl fun q _ ↦ by rw [← Finset.Nat.sum_antidiagonal_swap]; rfl
      rw [hswap, sum_antidiag_assoc p.2 fun c b d ↦ u p.1 c * v b d]
    rw [hstep2, ← sum_antidiag_assoc n fun a c m ↦ ∑ s ∈ Finset.antidiagonal m, u a c * v s.1 s.2]
  map_zero' := by apply PowerSeries.ext; intro n; simp [coeff_hoffmanSeriesEndFun]
  map_add' F G := by
    apply PowerSeries.ext; intro n
    simp [coeff_hoffmanSeriesEndFun, map_add, Finset.sum_add_distrib]
  commutes' r := by
    apply PowerSeries.ext; intro n
    rw [coeff_hoffmanSeriesEndFun, PowerSeries.algebraMap_apply, Finset.sum_eq_single (0, n)]
    · rw [PowerSeries.coeff_zero_C, (hoffmanLetterAlgHom fx fy).commutes r,
        PowerSeries.algebraMap_apply]
    · rintro ⟨i, j⟩ hij hne
      have hi : i ≠ 0 := fun h0 ↦ hne <| by
        subst h0; rw [Finset.mem_antidiagonal, zero_add] at hij; exact Prod.ext rfl hij
      rw [PowerSeries.coeff_C_of_ne_zero hi, map_zero, map_zero]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) h

@[simp, grind =]
lemma coeff_hoffmanSeriesEnd (fx fy F : PowerSeries HoffmanAlgebra) (n : ℕ) :
    (hoffmanSeriesEnd fx fy F).coeff n =
      ∑ p ∈ Finset.antidiagonal n, (hoffmanLetterAlgHom fx fy (F.coeff p.1)).coeff p.2 :=
  coeff_hoffmanSeriesEndFun fx fy F n

@[simp]
lemma hoffmanSeriesEnd_C (fx fy : PowerSeries HoffmanAlgebra) (h : HoffmanAlgebra) :
    hoffmanSeriesEnd fx fy (PowerSeries.C h) = hoffmanLetterAlgHom fx fy h := by
  apply PowerSeries.ext; intro n
  rw [coeff_hoffmanSeriesEnd, Finset.sum_eq_single (0, n)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    have hi : i ≠ 0 := fun h0 ↦ hne <| by
      subst h0; rw [Finset.mem_antidiagonal, zero_add] at hij; exact Prod.ext rfl hij
    simp [PowerSeries.coeff_C, hi]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) h

@[simp]
lemma hoffmanSeriesEnd_X (fx fy : PowerSeries HoffmanAlgebra) :
    hoffmanSeriesEnd fx fy PowerSeries.X = PowerSeries.X := by
  apply PowerSeries.ext; intro n; rw [coeff_hoffmanSeriesEnd]
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_eq_single (1, n)]
    · simp [PowerSeries.coeff_X]
    · rintro ⟨i, j⟩ hij hne
      have hi : i ≠ 1 := fun h1 ↦ hne <| by
        subst h1; rw [Finset.mem_antidiagonal] at hij; exact Prod.ext rfl (by omega)
      simp [PowerSeries.coeff_X, hi]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h

lemma hoffmanSeriesEnd_C_hoffmanX (fx fy : PowerSeries HoffmanAlgebra) :
    hoffmanSeriesEnd fx fy (PowerSeries.C hoffmanX) = fx := by
  rw [hoffmanSeriesEnd_C, hoffmanLetterAlgHom_x]

lemma hoffmanSeriesEnd_C_hoffmanY (fx fy : PowerSeries HoffmanAlgebra) :
    hoffmanSeriesEnd fx fy (PowerSeries.C hoffmanY) = fy := by
  rw [hoffmanSeriesEnd_C, hoffmanLetterAlgHom_y]

private lemma hoffmanAlgHom_eq_of_xy {A : Type*} [Semiring A] [Algebra ℚ A]
    {φ ψ : HoffmanAlgebra →ₐ[ℚ] A} (hx : φ hoffmanX = ψ hoffmanX) (hy : φ hoffmanY = ψ hoffmanY) :
    φ = ψ := by
  have hsingle (w : HoffmanWord) :
      φ (MonoidAlgebra.single w 1) = ψ (MonoidAlgebra.single w 1) := by
    induction w using FreeMonoid.inductionOn' with
    | one => exact φ.map_one.trans ψ.map_one.symm
    | of_mul a u ih =>
      rw [← one_mul (1 : ℚ), ← MonoidAlgebra.single_mul_single, map_mul, map_mul, ih]
      congr 1; cases a with | x => exact hx | y => exact hy
  apply AlgHom.ext; intro h
  rw [← MonoidAlgebra.sum_coeff_single h, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have h1 : MonoidAlgebra.single w (h.coeff w) = h.coeff w • MonoidAlgebra.single w 1 := by
    simp [MonoidAlgebra.smul_single]
  rw [h1, map_smul, map_smul, hsingle w]

lemma hoffmanSeriesEnd_id :
    hoffmanSeriesEnd (PowerSeries.C hoffmanX) (PowerSeries.C hoffmanY) =
      AlgHom.id ℚ (PowerSeries HoffmanAlgebra) := by
  let C_alg : HoffmanAlgebra →ₐ[ℚ] PowerSeries HoffmanAlgebra :=
    { PowerSeries.C with commutes' := fun _ ↦ PowerSeries.algebraMap_apply.symm }
  have hC : hoffmanLetterAlgHom (PowerSeries.C hoffmanX) (PowerSeries.C hoffmanY) = C_alg :=
    hoffmanAlgHom_eq_of_xy (hoffmanLetterAlgHom_x _ _) (hoffmanLetterAlgHom_y _ _)
  apply AlgHom.ext; intro F; apply PowerSeries.ext; intro n
  simp only [AlgHom.id_apply, coeff_hoffmanSeriesEnd]
  rw [Finset.sum_eq_single (n, 0)]
  · rw [show hoffmanLetterAlgHom (PowerSeries.C hoffmanX) (PowerSeries.C hoffmanY) (F.coeff n) =
        PowerSeries.C (F.coeff n) from AlgHom.congr_fun hC (F.coeff n)]
    exact PowerSeries.coeff_zero_C (F.coeff n)
  · rintro ⟨i, j⟩ hij hne
    have hj : j ≠ 0 := fun h0 ↦ hne <| by
      subst h0; rw [Finset.mem_antidiagonal, add_zero] at hij; exact Prod.ext hij rfl
    rw [show hoffmanLetterAlgHom (PowerSeries.C hoffmanX) (PowerSeries.C hoffmanY) (F.coeff i) =
        PowerSeries.C (F.coeff i) from AlgHom.congr_fun hC (F.coeff i)]
    exact PowerSeries.coeff_C_of_ne_zero hj
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) h

lemma hoffmanSeriesEnd_comp (fx₁ fy₁ fx₂ fy₂ : PowerSeries HoffmanAlgebra) :
    (hoffmanSeriesEnd fx₂ fy₂).comp (hoffmanSeriesEnd fx₁ fy₁) =
      hoffmanSeriesEnd (hoffmanSeriesEnd fx₂ fy₂ fx₁) (hoffmanSeriesEnd fx₂ fy₂ fy₁) := by
  have halg : (hoffmanSeriesEnd fx₂ fy₂).comp (hoffmanLetterAlgHom fx₁ fy₁) =
      hoffmanLetterAlgHom (hoffmanSeriesEnd fx₂ fy₂ fx₁) (hoffmanSeriesEnd fx₂ fy₂ fy₁) :=
    hoffmanAlgHom_eq_of_xy (by simp [hoffmanLetterAlgHom_x]) (by simp [hoffmanLetterAlgHom_y])
  apply AlgHom.ext; intro F; apply PowerSeries.ext; intro n
  simp only [AlgHom.comp_apply, coeff_hoffmanSeriesEnd]
  have h1 : (∑ p ∈ Finset.antidiagonal n, (hoffmanLetterAlgHom fx₂ fy₂
        (∑ q ∈ Finset.antidiagonal p.1,
          (hoffmanLetterAlgHom fx₁ fy₁ (F.coeff q.1)).coeff q.2)).coeff p.2) =
      ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1,
        (hoffmanLetterAlgHom fx₂ fy₂
          ((hoffmanLetterAlgHom fx₁ fy₁ (F.coeff q.1)).coeff q.2)).coeff p.2 :=
    Finset.sum_congr rfl fun p _ ↦ by simp [map_sum]
  have h2 : (∑ p ∈ Finset.antidiagonal n,
        (hoffmanLetterAlgHom (hoffmanSeriesEnd fx₂ fy₂ fx₁)
          (hoffmanSeriesEnd fx₂ fy₂ fy₁) (F.coeff p.1)).coeff p.2) =
      ∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2,
        (hoffmanLetterAlgHom fx₂ fy₂
          ((hoffmanLetterAlgHom fx₁ fy₁ (F.coeff p.1)).coeff r.1)).coeff r.2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← AlgHom.congr_fun halg (F.coeff p.1), AlgHom.comp_apply, coeff_hoffmanSeriesEnd]
  rw [h1, h2]
  exact sum_antidiag_assoc n fun a b j ↦
    (hoffmanLetterAlgHom fx₂ fy₂ ((hoffmanLetterAlgHom fx₁ fy₁ (F.coeff a)).coeff b)).coeff j

/-! ### Section 3: The Geometric Series $(1 - c y t)^{-1}$ and IKZ Automorphisms -/

/-- The geometric formal power series $(1 - c y t)^{-1} = \sum_{n=0}^\infty c^n y^n t^n$ in
$\mathfrak{H}[[t]]$. -/
noncomputable def invOneSubYT (c : ℚ) : PowerSeries HoffmanAlgebra :=
  PowerSeries.mk fun n ↦ (c ^ n) • hoffmanY ^ n

@[simp, grind =] lemma coeff_invOneSubYT (c : ℚ) (n : ℕ) :
    (invOneSubYT c).coeff n = (c ^ n) • hoffmanY ^ n :=
  PowerSeries.coeff_mk n (fun m ↦ (c ^ m) • hoffmanY ^ m)

lemma one_sub_yt_mul_invOneSubYT (c : ℚ) :
    (1 - PowerSeries.C (c • hoffmanY) * PowerSeries.X) * invOneSubYT c = 1 := by
  apply PowerSeries.ext; intro n; cases n with
  | zero => simp [PowerSeries.coeff_mul]
  | succ n =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, coeff_invOneSubYT, coeff_invOneSubYT, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n), smul_mul_smul_comm, pow_succ', pow_succ', sub_self]

lemma invOneSubYT_mul_one_sub_yt (c : ℚ) :
    invOneSubYT c * (1 - PowerSeries.C (c • hoffmanY) * PowerSeries.X) = 1 := by
  apply PowerSeries.ext; intro n; cases n with
  | zero => simp [PowerSeries.coeff_mul]
  | succ n =>
    rw [mul_sub, mul_one, map_sub, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_mul_C, coeff_invOneSubYT, coeff_invOneSubYT, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n), smul_mul_smul_comm, pow_succ, pow_succ, sub_self]

lemma invOneSubYT_eq_invOfUnit (c : ℚ) :
    invOneSubYT c =
      PowerSeries.invOfUnit (1 - PowerSeries.C (c • hoffmanY) * PowerSeries.X) 1 := by
  have h0 : PowerSeries.constantCoeff (1 - PowerSeries.C (c • hoffmanY) * PowerSeries.X) =
      ((1 : HoffmanAlgebraˣ) : HoffmanAlgebra) := by simp
  calc
    invOneSubYT c = invOneSubYT c * ((1 - PowerSeries.C (c • hoffmanY) * PowerSeries.X) *
          PowerSeries.invOfUnit (1 - PowerSeries.C (c • hoffmanY) * PowerSeries.X) 1) := by
        rw [PowerSeries.mul_invOfUnit _ 1 h0, mul_one]
    _ = _ := by rw [← mul_assoc, invOneSubYT_mul_one_sub_yt, one_mul]

private lemma hoffmanY_pow_mem_hoffmanOne (n : ℕ) : hoffmanY ^ n ∈ HoffmanOne := by
  induction n with
  | zero => exact single_mem_hoffmanOne (Or.inl rfl) 1
  | succ m ihm => rw [pow_succ]; exact mul_mem_hoffmanOne ihm hoffmanY_mem_hoffmanOne

/-- Signed reversal sends $(1 - c y t)^{-1}$ to $(1 + c y t)^{-1}$. -/
@[simp] lemma seriesSignedRev_invOneSubYT (c : ℚ) :
    seriesSignedRev (invOneSubYT c) = invOneSubYT (-c) := by
  apply PowerSeries.ext; intro n
  rw [coeff_seriesSignedRev, coeff_invOneSubYT, coeff_invOneSubYT, map_smul]
  have hy : hoffmanSignedRev (hoffmanY ^ n) = ((-1 : ℚ) ^ n) • hoffmanY ^ n := by
    induction n with
    | zero => simp
    | succ n ihn =>
      have hrevY : hoffmanSignedRev hoffmanY = (-1 : ℚ) • hoffmanY := by
        have hy1 : IsHoffmanOneWord (FreeMonoid.of .y) := Or.inr rfl
        rw [hoffmanY_def, hoffmanSignedRev_single, ite_eq_left hy1]
        have h1 : hoffmanOneWordRev (FreeMonoid.of .y) = FreeMonoid.of .y := by
          simpa [hoffmanWordOfIndex_cons] using hoffmanOneWordRev_wordOfIndex [1]
        simp [h1]
      rw [pow_succ', hoffmanSignedRev_mul hoffmanY_mem_hoffmanOne (hoffmanY_pow_mem_hoffmanOne n),
        ihn, hrevY, smul_mul_smul_comm, ← pow_succ (-1 : ℚ) n, pow_mul_comm']
  rw [hy, smul_smul, ← mul_pow, show c * (-1 : ℚ) = -c by ring]

private lemma ikzShuffleEnd_invOneSubYT_neg (a : ℚ) :
    hoffmanSeriesEnd (invOneSubYT a * PowerSeries.C hoffmanX)
        (invOneSubYT a * PowerSeries.C hoffmanY) (invOneSubYT (-a)) =
      1 - PowerSeries.C (a • hoffmanY) * PowerSeries.X := by
  set Φ := hoffmanSeriesEnd (invOneSubYT a * PowerSeries.C hoffmanX)
    (invOneSubYT a * PowerSeries.C hoffmanY)
  have h1 : Φ (1 - PowerSeries.C ((-a) • hoffmanY) * PowerSeries.X) * Φ (invOneSubYT (-a)) = 1 := by
    rw [← map_mul, one_sub_yt_mul_invOneSubYT, map_one]
  have h2 : Φ (1 - PowerSeries.C ((-a) • hoffmanY) * PowerSeries.X) = invOneSubYT a := by
    rw [map_sub, map_one, map_mul, powerSeries_C_smul, map_smul, hoffmanSeriesEnd_C_hoffmanY,
      hoffmanSeriesEnd_X]
    have hmul : (1 - PowerSeries.C (a • hoffmanY) * PowerSeries.X) *
          (1 - (-a) • (invOneSubYT a * PowerSeries.C hoffmanY) * PowerSeries.X) = 1 := by
      rw [mul_sub, mul_one, neg_smul, neg_mul, mul_neg, sub_neg_eq_add, smul_mul_assoc,
        mul_smul_comm, ← mul_assoc, ← mul_assoc, one_sub_yt_mul_invOneSubYT, one_mul,
        ← smul_mul_assoc, ← powerSeries_C_smul, sub_add_cancel]
    calc
      1 - (-a) • (invOneSubYT a * PowerSeries.C hoffmanY) * PowerSeries.X
        = invOneSubYT a * ((1 - PowerSeries.C (a • hoffmanY) * PowerSeries.X) *
            (1 - (-a) • (invOneSubYT a * PowerSeries.C hoffmanY) * PowerSeries.X)) := by
            rw [← mul_assoc, invOneSubYT_mul_one_sub_yt, one_mul]
      _ = invOneSubYT a := by rw [hmul, mul_one]
  rw [h2] at h1
  calc
    Φ (invOneSubYT (-a))
      = (1 - PowerSeries.C (a • hoffmanY) * PowerSeries.X) *
          (invOneSubYT a * Φ (invOneSubYT (-a))) := by
        rw [← mul_assoc, one_sub_yt_mul_invOneSubYT, one_mul]
    _ = 1 - PowerSeries.C (a • hoffmanY) * PowerSeries.X := by rw [h1, mul_one]

/-- The Ihara--Kaneko--Zagier shuffle automorphism $\Phi_{ct}^{\mathrm{sh}} : \mathfrak{H}[[t]]
\xrightarrow{\sim} \mathfrak{H}[[t]]$ sending $x \mapsto (1 - c y t)^{-1} x$,
$y \mapsto (1 - c y t)^{-1} y$, and $t \mapsto t$, with inverse $\Phi_{-ct}^{\mathrm{sh}}$. -/
@[expose] noncomputable def ikzShuffleEquiv (c : ℚ) :
    PowerSeries HoffmanAlgebra ≃ₐ[ℚ] PowerSeries HoffmanAlgebra :=
  AlgEquiv.ofAlgHom
    (hoffmanSeriesEnd (invOneSubYT c * PowerSeries.C hoffmanX)
      (invOneSubYT c * PowerSeries.C hoffmanY))
    (hoffmanSeriesEnd (invOneSubYT (-c) * PowerSeries.C hoffmanX)
      (invOneSubYT (-c) * PowerSeries.C hoffmanY))
    (by
      rw [hoffmanSeriesEnd_comp, map_mul, map_mul, ikzShuffleEnd_invOneSubYT_neg c,
        hoffmanSeriesEnd_C_hoffmanX, hoffmanSeriesEnd_C_hoffmanY, ← mul_assoc, ← mul_assoc,
        one_sub_yt_mul_invOneSubYT, one_mul, one_mul, hoffmanSeriesEnd_id])
    (by
      have h := ikzShuffleEnd_invOneSubYT_neg (-c); rw [neg_neg] at h
      rw [hoffmanSeriesEnd_comp, map_mul, map_mul, h,
        hoffmanSeriesEnd_C_hoffmanX, hoffmanSeriesEnd_C_hoffmanY, ← mul_assoc, ← mul_assoc,
        one_sub_yt_mul_invOneSubYT, one_mul, one_mul, hoffmanSeriesEnd_id])

@[simp] lemma ikzShuffleEquiv_C_hoffmanX (c : ℚ) :
    ikzShuffleEquiv c (PowerSeries.C hoffmanX) = invOneSubYT c * PowerSeries.C hoffmanX :=
  hoffmanSeriesEnd_C_hoffmanX _ _

@[simp] lemma ikzShuffleEquiv_C_hoffmanY (c : ℚ) :
    ikzShuffleEquiv c (PowerSeries.C hoffmanY) = invOneSubYT c * PowerSeries.C hoffmanY :=
  hoffmanSeriesEnd_C_hoffmanY _ _

@[simp] lemma ikzShuffleEquiv_X (c : ℚ) : ikzShuffleEquiv c PowerSeries.X = PowerSeries.X :=
  hoffmanSeriesEnd_X _ _

/-- The geometric formal power series
$(1 + c(x + y)t)^{-1} = \sum_{n=0}^\infty (-c)^n (x + y)^n t^n$ in $\mathfrak{H}[[t]]$. -/
noncomputable def invOneAddXYT (c : ℚ) : PowerSeries HoffmanAlgebra :=
  PowerSeries.mk fun n ↦ ((-c) ^ n) • (hoffmanX + hoffmanY) ^ n

@[simp, grind =] lemma coeff_invOneAddXYT (c : ℚ) (n : ℕ) :
    (invOneAddXYT c).coeff n = ((-c) ^ n) • (hoffmanX + hoffmanY) ^ n :=
  PowerSeries.coeff_mk n (fun m ↦ ((-c) ^ m) • (hoffmanX + hoffmanY) ^ m)

private lemma one_add_xyt_mul_invOneAddXYT (c : ℚ) :
    (1 + PowerSeries.C (c • (hoffmanX + hoffmanY)) * PowerSeries.X) * invOneAddXYT c = 1 := by
  apply PowerSeries.ext; intro n; cases n with
  | zero => simp [PowerSeries.coeff_mul]
  | succ n =>
    rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, coeff_invOneAddXYT, coeff_invOneAddXYT, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n), smul_mul_smul_comm, pow_succ', pow_succ', neg_mul,
      neg_smul, neg_add_cancel]

private lemma invOneAddXYT_mul_one_add_xyt (c : ℚ) :
    invOneAddXYT c * (1 + PowerSeries.C (c • (hoffmanX + hoffmanY)) * PowerSeries.X) = 1 := by
  apply PowerSeries.ext; intro n; cases n with
  | zero => simp [PowerSeries.coeff_mul]
  | succ n =>
    rw [mul_add, mul_one, map_add, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_mul_C, coeff_invOneAddXYT, coeff_invOneAddXYT, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n), smul_mul_smul_comm, pow_succ, pow_succ, mul_neg,
      neg_smul, neg_add_cancel]

/-- Forward algebra endomorphism for `ikzStuffleEquiv`. -/
@[expose] noncomputable def ikzStuffleHom (c : ℚ) :
    PowerSeries HoffmanAlgebra →ₐ[ℚ] PowerSeries HoffmanAlgebra :=
  hoffmanSeriesEnd (PowerSeries.C hoffmanX)
    (invOneSubYT c * PowerSeries.C hoffmanY * (1 + PowerSeries.C (c • hoffmanX) * PowerSeries.X))

/-- Inverse algebra endomorphism for `ikzStuffleEquiv`. -/
@[expose] noncomputable def ikzStuffleInvHom (c : ℚ) :
    PowerSeries HoffmanAlgebra →ₐ[ℚ] PowerSeries HoffmanAlgebra :=
  hoffmanSeriesEnd (PowerSeries.C hoffmanX) (PowerSeries.C hoffmanY * invOneAddXYT c)

lemma ikzStuffleHom_comp_inv (c : ℚ) :
    (ikzStuffleHom c).comp (ikzStuffleInvHom c) = AlgHom.id ℚ (PowerSeries HoffmanAlgebra) := by
  have hY : ikzStuffleHom c (PowerSeries.C hoffmanY) =
      invOneSubYT c * PowerSeries.C hoffmanY * (1 + PowerSeries.C (c • hoffmanX) * PowerSeries.X) :=
    hoffmanSeriesEnd_C_hoffmanY _ _
  have hX : ikzStuffleHom c (PowerSeries.C hoffmanX) = PowerSeries.C hoffmanX :=
    hoffmanSeriesEnd_C_hoffmanX _ _
  have hlin : ikzStuffleHom c (1 + PowerSeries.C (c • (hoffmanX + hoffmanY)) * PowerSeries.X) =
      1 + PowerSeries.C (c • hoffmanX) * PowerSeries.X +
        c • (ikzStuffleHom c (PowerSeries.C hoffmanY) * PowerSeries.X) := by
    rw [map_add, map_one, map_mul, smul_add, map_add, powerSeries_C_smul, powerSeries_C_smul,
      map_add, map_smul, map_smul, hX, ← powerSeries_C_smul,
      show ikzStuffleHom c PowerSeries.X = PowerSeries.X from hoffmanSeriesEnd_X _ _,
      add_mul, ← add_assoc, smul_mul_assoc]
  have hrel : (1 - PowerSeries.C (c • hoffmanY) * PowerSeries.X) *
      ikzStuffleHom c (PowerSeries.C hoffmanY) =
      PowerSeries.C hoffmanY * (1 + PowerSeries.C (c • hoffmanX) * PowerSeries.X) := by
    rw [hY, ← mul_assoc, ← mul_assoc, one_sub_yt_mul_invOneSubYT, one_mul]
  have hrel' : ikzStuffleHom c (PowerSeries.C hoffmanY) =
      PowerSeries.C hoffmanY * (1 + PowerSeries.C (c • hoffmanX) * PowerSeries.X) +
        PowerSeries.C (c • hoffmanY) *
          (ikzStuffleHom c (PowerSeries.C hoffmanY) * PowerSeries.X) := by
    rw [sub_mul, one_mul, mul_assoc, PowerSeries.X_mul, ← mul_assoc, sub_eq_iff_eq_add] at hrel
    exact hrel.trans (by rw [mul_assoc])
  have hΦ_factor : PowerSeries.C hoffmanY *
      ikzStuffleHom c (1 + PowerSeries.C (c • (hoffmanX + hoffmanY)) * PowerSeries.X) =
      ikzStuffleHom c (PowerSeries.C hoffmanY) := by
    rw [hlin, mul_add, mul_smul_comm, ← smul_mul_assoc, ← powerSeries_C_smul, ← hrel']
  have hΦ_y : ikzStuffleHom c (PowerSeries.C hoffmanY * invOneAddXYT c) =
      PowerSeries.C hoffmanY := by
    rw [map_mul, ← hΦ_factor, mul_assoc, ← map_mul, one_add_xyt_mul_invOneAddXYT, map_one, mul_one]
  change (hoffmanSeriesEnd _ _).comp (hoffmanSeriesEnd _ _) = _
  rw [hoffmanSeriesEnd_comp, hoffmanSeriesEnd_C_hoffmanX]
  exact (congrArg (hoffmanSeriesEnd (PowerSeries.C hoffmanX)) hΦ_y).trans hoffmanSeriesEnd_id

lemma ikzStuffleInvHom_comp (c : ℚ) :
    (ikzStuffleInvHom c).comp (ikzStuffleHom c) = AlgHom.id ℚ (PowerSeries HoffmanAlgebra) := by
  have hY : ikzStuffleInvHom c (PowerSeries.C hoffmanY) = PowerSeries.C hoffmanY * invOneAddXYT c :=
    hoffmanSeriesEnd_C_hoffmanY _ _
  have h1 : ikzStuffleInvHom c (PowerSeries.C hoffmanY) *
      (1 + PowerSeries.C (c • (hoffmanX + hoffmanY)) * PowerSeries.X) = PowerSeries.C hoffmanY := by
    rw [hY, mul_assoc, invOneAddXYT_mul_one_add_xyt, mul_one]
  have hΨ_sub : ikzStuffleInvHom c (1 - PowerSeries.C (c • hoffmanY) * PowerSeries.X) =
      1 - c • (ikzStuffleInvHom c (PowerSeries.C hoffmanY) * PowerSeries.X) := by
    rw [map_sub, map_one, map_mul, powerSeries_C_smul, map_smul,
      show ikzStuffleInvHom c PowerSeries.X = PowerSeries.X from hoffmanSeriesEnd_X _ _,
      smul_mul_assoc]
  have hΨ_rel : ikzStuffleInvHom c (1 - PowerSeries.C (c • hoffmanY) * PowerSeries.X) *
      PowerSeries.C hoffmanY =
      ikzStuffleInvHom c (PowerSeries.C hoffmanY) *
        (1 + PowerSeries.C (c • hoffmanX) * PowerSeries.X) := by
    rw [hΨ_sub, sub_mul, one_mul, sub_eq_iff_eq_add]
    have hadd : (1 + PowerSeries.C (c • (hoffmanX + hoffmanY)) * PowerSeries.X) =
        (1 + PowerSeries.C (c • hoffmanX) * PowerSeries.X) +
          PowerSeries.C (c • hoffmanY) * PowerSeries.X := by
      rw [smul_add, map_add, add_mul, add_assoc]
    rw [hadd, mul_add] at h1
    have hterm : c • (ikzStuffleInvHom c (PowerSeries.C hoffmanY) * PowerSeries.X) *
        PowerSeries.C hoffmanY =
        ikzStuffleInvHom c (PowerSeries.C hoffmanY) *
          (PowerSeries.C (c • hoffmanY) * PowerSeries.X) := by
      rw [smul_mul_assoc, mul_assoc, PowerSeries.X_mul, ← mul_assoc, ← mul_smul_comm,
        mul_assoc, mul_smul_comm, ← smul_mul_assoc, ← powerSeries_C_smul]
    exact h1.symm.trans (congrArg (ikzStuffleInvHom c (PowerSeries.C hoffmanY) *
      (1 + PowerSeries.C (c • hoffmanX) * PowerSeries.X) + ·) hterm.symm)
  have hΨ_y : ikzStuffleInvHom c (invOneSubYT c * PowerSeries.C hoffmanY *
        (1 + PowerSeries.C (c • hoffmanX) * PowerSeries.X)) = PowerSeries.C hoffmanY := by
    have hunit : ikzStuffleInvHom c (invOneSubYT c) *
        ikzStuffleInvHom c (1 - PowerSeries.C (c • hoffmanY) * PowerSeries.X) = 1 := by
      rw [← map_mul, invOneSubYT_mul_one_sub_yt, map_one]
    have hX : ikzStuffleInvHom c (1 + PowerSeries.C (c • hoffmanX) * PowerSeries.X) =
        1 + PowerSeries.C (c • hoffmanX) * PowerSeries.X := by
      rw [map_add, map_one, map_mul, powerSeries_C_smul, map_smul,
        show ikzStuffleInvHom c (PowerSeries.C hoffmanX) = PowerSeries.C hoffmanX from
          hoffmanSeriesEnd_C_hoffmanX _ _,
        show ikzStuffleInvHom c PowerSeries.X = PowerSeries.X from hoffmanSeriesEnd_X _ _,
        ← powerSeries_C_smul]
    rw [map_mul, map_mul, hX, mul_assoc, ← hΨ_rel, ← mul_assoc, hunit, one_mul]
  change (hoffmanSeriesEnd _ _).comp (hoffmanSeriesEnd _ _) = _
  rw [hoffmanSeriesEnd_comp, hoffmanSeriesEnd_C_hoffmanX]
  exact (congrArg (hoffmanSeriesEnd (PowerSeries.C hoffmanX)) hΨ_y).trans hoffmanSeriesEnd_id

/-- The Ihara--Kaneko--Zagier stuffle automorphism $\Phi_{ct}^* : \mathfrak{H}[[t]]
\xrightarrow{\sim} \mathfrak{H}[[t]]$ sending $x \mapsto x$,
$y \mapsto (1 - c y t)^{-1} y (1 + c x t)$, and $t \mapsto t$, with inverse sending
$x \mapsto x$ and $y \mapsto y (1 + c(x + y)t)^{-1}$. -/
@[expose] noncomputable def ikzStuffleEquiv (c : ℚ) :
    PowerSeries HoffmanAlgebra ≃ₐ[ℚ] PowerSeries HoffmanAlgebra :=
  AlgEquiv.ofAlgHom (ikzStuffleHom c) (ikzStuffleInvHom c)
    (ikzStuffleHom_comp_inv c) (ikzStuffleInvHom_comp c)

@[simp] lemma ikzStuffleEquiv_C_hoffmanX (c : ℚ) :
    ikzStuffleEquiv c (PowerSeries.C hoffmanX) = PowerSeries.C hoffmanX :=
  hoffmanSeriesEnd_C_hoffmanX _ _

@[simp] lemma ikzStuffleEquiv_C_hoffmanY (c : ℚ) :
    ikzStuffleEquiv c (PowerSeries.C hoffmanY) =
      invOneSubYT c * PowerSeries.C hoffmanY * (1 + PowerSeries.C (c • hoffmanX) * PowerSeries.X) :=
  hoffmanSeriesEnd_C_hoffmanY _ _

@[simp] lemma ikzStuffleEquiv_X (c : ℚ) : ikzStuffleEquiv c PowerSeries.X = PowerSeries.X :=
  hoffmanSeriesEnd_X _ _

/-! ### Section 4: IKZ Shuffle and Stuffle Multiplication Identities -/

private lemma coeff_seriesBilinearLift_C_left
    (B : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra)
    (h : HoffmanAlgebra) (G : PowerSeries HoffmanAlgebra) (m : ℕ) :
    (seriesBilinearLift B (PowerSeries.C h) G).coeff m = B h (G.coeff m) := by
  rw [coeff_seriesBilinearLift, Finset.sum_eq_single (0, m)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    have hi : i ≠ 0 := fun h0 ↦ hne <| by
      subst h0; rw [Finset.mem_antidiagonal, zero_add] at hij; exact Prod.ext rfl hij
    simp [PowerSeries.coeff_C, hi]
  · intro h0; exact absurd (Finset.mem_antidiagonal.mpr (zero_add m)) h0

private lemma coeff_hoffmanSeriesEnd_mul (fx fy F G : PowerSeries HoffmanAlgebra) (n : ℕ) :
    (hoffmanSeriesEnd fx fy F * G).coeff n =
      ∑ p ∈ Finset.antidiagonal n,
        (hoffmanSeriesEnd fx fy (PowerSeries.C (F.coeff p.1)) * G).coeff p.2 := by
  simp only [PowerSeries.coeff_mul, coeff_hoffmanSeriesEnd, hoffmanSeriesEnd_C, Finset.sum_mul]
  exact sum_antidiag_assoc n fun a b j ↦
    (hoffmanLetterAlgHom fx fy (F.coeff a)).coeff b * G.coeff j

/-- **IKZ shuffle identity for $(1 - c y t)^{-1}$**: for every $c \in \mathbb{Q}$ and every
$F \in \mathfrak{H}[[t]]$,
$$F \mathbin{\mathrm{sh}} (1 - c y t)^{-1} = \Phi_{ct}^{\mathrm{sh}}(F) \cdot (1 - c y t)^{-1}.$$ -/
theorem seriesShuffle_invOneSubYT (c : ℚ) (F : PowerSeries HoffmanAlgebra) :
    seriesShuffle F (invOneSubYT c) = ikzShuffleEquiv c F * invOneSubYT c := by
  have hcoeff_C (h : HoffmanAlgebra) (m : ℕ) :
      (seriesShuffle (PowerSeries.C h) (invOneSubYT c)).coeff m =
        (c ^ m) • hoffmanShuffle h (hoffmanY ^ m) := by
    change (seriesBilinearLift hoffmanShuffle _ _).coeff m = _
    rw [coeff_seriesBilinearLift_C_left, coeff_invOneSubYT, map_smul]
  have hsingle (w : HoffmanWord) :
      seriesShuffle (PowerSeries.C (MonoidAlgebra.single w 1)) (invOneSubYT c) =
        ikzShuffleEquiv c (PowerSeries.C (MonoidAlgebra.single w 1)) * invOneSubYT c := by
    induction w using FreeMonoid.inductionOn' with
    | one => change seriesShuffle 1 (invOneSubYT c) = ikzShuffleEquiv c 1 * invOneSubYT c; simp
    | of_mul a u ih =>
      have hrec : (1 - PowerSeries.C (c • hoffmanY) * PowerSeries.X) *
            seriesShuffle (PowerSeries.C (MonoidAlgebra.single (FreeMonoid.of a * u) 1))
              (invOneSubYT c) =
          PowerSeries.C (MonoidAlgebra.single (FreeMonoid.of a) 1) *
            seriesShuffle (PowerSeries.C (MonoidAlgebra.single u 1)) (invOneSubYT c) := by
        apply PowerSeries.ext; intro n; cases n with
        | zero => simp [PowerSeries.coeff_mul, coeff_seriesShuffle, MonoidAlgebra.single_mul_single]
        | succ n =>
          rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, hcoeff_C, hcoeff_C, hcoeff_C]
          have hy_pow (m : ℕ) : hoffmanY ^ m = MonoidAlgebra.single (FreeMonoid.of .y ^ m) 1 := by
            rw [hoffmanY_def, MonoidAlgebra.single_pow, one_pow]
          have hsh : hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * u) 1)
                (hoffmanY ^ (n + 1)) =
              MonoidAlgebra.single (FreeMonoid.of a) 1 *
                  hoffmanShuffle (MonoidAlgebra.single u 1) (hoffmanY ^ (n + 1)) +
                hoffmanY *
                  hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * u) 1) (hoffmanY ^ n) := by
            rw [show hoffmanY ^ (n + 1) =
                MonoidAlgebra.single (FreeMonoid.of .y * FreeMonoid.of .y ^ n) 1 by
                  rw [hy_pow, pow_succ'],
              hy_pow n, hoffmanShuffle_of_mul_single a .y u (FreeMonoid.of .y ^ n), ← hoffmanY_def]
          rw [hsh, pow_succ' c n, smul_add, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
            smul_smul, add_sub_cancel_right]
      have hmul := congrArg (invOneSubYT c * ·) hrec
      rw [← mul_assoc, invOneSubYT_mul_one_sub_yt, one_mul, ← mul_assoc, ih] at hmul
      have hsplit : PowerSeries.C (MonoidAlgebra.single (FreeMonoid.of a * u) (1 : ℚ)) =
          PowerSeries.C (MonoidAlgebra.single (FreeMonoid.of a) 1) *
            PowerSeries.C (MonoidAlgebra.single u 1) := by
        rw [← PowerSeries.C.map_mul, MonoidAlgebra.single_mul_single, one_mul]
      rw [hmul, hsplit, map_mul, ← mul_assoc]
      congr 2; cases a with
      | x => exact (ikzShuffleEquiv_C_hoffmanX c).symm
      | y => exact (ikzShuffleEquiv_C_hoffmanY c).symm
  have hC (h : HoffmanAlgebra) :
      seriesShuffle (PowerSeries.C h) (invOneSubYT c) =
        ikzShuffleEquiv c (PowerSeries.C h) * invOneSubYT c := by
    rw [← MonoidAlgebra.sum_coeff_single h, Finsupp.sum, map_sum, map_sum, map_sum,
      LinearMap.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [show MonoidAlgebra.single w (h.coeff w) = h.coeff w • MonoidAlgebra.single w 1 by
      simp [MonoidAlgebra.smul_single],
      powerSeries_C_smul, map_smul, LinearMap.smul_apply, map_smul, smul_mul_assoc, hsingle w]
  apply PowerSeries.ext; intro n
  rw [coeff_seriesShuffle]
  change _ = (hoffmanSeriesEnd _ _ F * invOneSubYT c).coeff n
  rw [coeff_hoffmanSeriesEnd_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change _ = (ikzShuffleEquiv c (PowerSeries.C (F.coeff p.1)) * invOneSubYT c).coeff p.2
  rw [← hC (F.coeff p.1), hcoeff_C, coeff_invOneSubYT, map_smul]

/-- **IKZ shuffle identity for $(1 - yt)^{-1}$**:
$F \mathbin{\mathrm{sh}} (1 - yt)^{-1} = \Phi_t^{\mathrm{sh}}(F) (1 - yt)^{-1}$. -/
theorem seriesShuffle_inv_one_sub_yt (F : PowerSeries HoffmanAlgebra) :
    seriesShuffle F (invOneSubYT 1) = ikzShuffleEquiv 1 F * invOneSubYT 1 :=
  seriesShuffle_invOneSubYT 1 F

/-- **IKZ shuffle identity for $(1 + yt)^{-1}$**:
$F \mathbin{\mathrm{sh}} (1 + yt)^{-1} = \Phi_{-t}^{\mathrm{sh}}(F) (1 + yt)^{-1}$. -/
theorem seriesShuffle_inv_one_add_yt (F : PowerSeries HoffmanAlgebra) :
    seriesShuffle F (invOneSubYT (-1)) = ikzShuffleEquiv (-1) F * invOneSubYT (-1) :=
  seriesShuffle_invOneSubYT (-1) F

/-- **IKZ stuffle identity for $(1 - c y t)^{-1}$**: for every $c \in \mathbb{Q}$ and every
$F \in \mathfrak{H}^1[[t]]$,
$$F * (1 - c y t)^{-1} = \Phi_{ct}^*(F) \cdot (1 - c y t)^{-1}.$$ -/
theorem seriesStuffle_invOneSubYT (c : ℚ) {F : PowerSeries HoffmanAlgebra}
    (hF : ∀ n, F.coeff n ∈ HoffmanOne) :
    seriesStuffle F (invOneSubYT c) = ikzStuffleEquiv c F * invOneSubYT c := by
  have hcoeff_C (h : HoffmanAlgebra) (m : ℕ) :
      (seriesStuffle (PowerSeries.C h) (invOneSubYT c)).coeff m =
        (c ^ m) • hoffmanStuffle h (hoffmanY ^ m) := by
    change (seriesBilinearLift hoffmanStuffle _ _).coeff m = _
    rw [coeff_seriesBilinearLift_C_left, coeff_invOneSubYT, map_smul]
  have hsingle (ks : List ℕ+) :
      seriesStuffle (PowerSeries.C (MonoidAlgebra.single (hoffmanPosIndexEquiv ks).val 1))
          (invOneSubYT c) =
        ikzStuffleEquiv c (PowerSeries.C (MonoidAlgebra.single (hoffmanPosIndexEquiv ks).val 1)) *
          invOneSubYT c := by
    induction ks with
    | nil =>
      rw [show PowerSeries.C (MonoidAlgebra.single (hoffmanPosIndexEquiv []).val (1 : ℚ)) = 1
          from rfl, map_one (ikzStuffleEquiv c), one_mul, seriesStuffle_one_left]
      intro n; rw [coeff_invOneSubYT]
      exact Submodule.smul_mem _ _ (hoffmanY_pow_mem_hoffmanOne n)
    | cons a us ih =>
      let wIdx (vs : List ℕ+) : HoffmanAlgebra :=
          MonoidAlgebra.single (hoffmanPosIndexEquiv vs).val 1
      have hpos_one (m : ℕ) : hoffmanY ^ m = wIdx (List.replicate m 1) := by
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [pow_succ', ihm]; dsimp only [wIdx]
          rw [List.replicate_succ, hoffmanPosIndexEquiv_apply, hoffmanPosIndexEquiv_apply,
            List.map_cons, hoffmanWordOfIndex_cons, PNat.val_ofNat, Nat.sub_self, pow_zero, mul_one,
            hoffmanY_def, MonoidAlgebra.single_mul_single, one_mul]
      have hsingle_cons (b : ℕ+) (vs : List ℕ+) :
          MonoidAlgebra.single (hoffmanPosIndexEquiv (b :: vs)).val (1 : ℚ) =
            hoffmanZ b.val * MonoidAlgebra.single (hoffmanPosIndexEquiv vs).val 1 := by
        rw [hoffmanPosIndexEquiv_apply, List.map_cons, hoffmanWordOfIndex_cons, hoffmanZ_def,
          hoffmanY_def, show hoffmanX ^ (b.val - 1) =
            MonoidAlgebra.single (FreeMonoid.of .x ^ (b.val - 1)) 1 by
              rw [hoffmanX_def, MonoidAlgebra.single_pow, one_pow],
          MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, one_mul,
          hoffmanPosIndexEquiv_apply]
      have hrec : (1 - PowerSeries.C (c • hoffmanY) * PowerSeries.X) *
            seriesStuffle (PowerSeries.C (wIdx (a :: us))) (invOneSubYT c) =
          PowerSeries.C (hoffmanZ a.val) * (1 + PowerSeries.C (c • hoffmanX) * PowerSeries.X) *
            seriesStuffle (PowerSeries.C (wIdx us)) (invOneSubYT c) := by
        apply PowerSeries.ext; intro n; cases n with
        | zero =>
          simp only [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
            map_sub, map_add, PowerSeries.coeff_one, ite_true, PowerSeries.coeff_zero_C,
            PowerSeries.coeff_zero_X, mul_zero, sub_zero, add_zero, one_mul, mul_one, hcoeff_C,
            pow_zero, one_smul]
          rw [hoffmanStuffle_one_right (single_mem_hoffmanOne (hoffmanPosIndexEquiv
              (a :: us)).property 1),
            hoffmanStuffle_one_right (single_mem_hoffmanOne (hoffmanPosIndexEquiv us).property 1),
            hsingle_cons]
        | succ n =>
          rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_succ_X_mul, mul_add, mul_one, add_mul, map_add,
            PowerSeries.coeff_C_mul, mul_assoc, mul_assoc, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
            hcoeff_C, hcoeff_C, hcoeff_C, hcoeff_C, hpos_one (n + 1), hpos_one n,
            List.replicate_succ]
          have hst_rec : hoffmanStuffle (wIdx (a :: us)) (wIdx (1 :: List.replicate n 1)) =
              hoffmanZ a.val * hoffmanStuffle (wIdx us) (wIdx (1 :: List.replicate n 1)) +
                hoffmanY * hoffmanStuffle (wIdx (a :: us)) (wIdx (List.replicate n 1)) +
                (hoffmanZ a.val * hoffmanX) *
                  hoffmanStuffle (wIdx us) (wIdx (List.replicate n 1)) := by
            have hza1 : hoffmanZ (a + 1).val = hoffmanZ a.val * hoffmanX := by
              rw [hoffmanZ_def, hoffmanZ_def,
                show (a + 1).val - 1 = (a.val - 1) + 1 by
                  change a.val + 1 - 1 = a.val - 1 + 1; have := a.pos; omega,
                pow_succ, mul_assoc]
            have hz1 : hoffmanZ (1 : ℕ+).val = hoffmanY := by simp [hoffmanZ_def]
            have hmul_sum (r : HoffmanAlgebra) (L : List HoffmanAlgebra) :
                r * L.sum = (L.map (r * ·)).sum := by
              induction L with | nil => simp | cons x xs ihx => simp [mul_add, ihx]
            dsimp only [wIdx]
            simp only [hoffmanStuffle_posIndex_single, indexStuffle_cons_cons, List.map_append,
              List.sum_append]
            congr 1
            · congr 1
              · rw [hmul_sum, List.map_map, List.map_map]; congr 1
                exact List.map_congr_left fun ms _ ↦ by
                  dsimp only [Function.comp_apply]; exact hsingle_cons a ms
              · rw [hmul_sum, List.map_map, List.map_map]; congr 1
                exact List.map_congr_left fun ms _ ↦ by
                  dsimp only [Function.comp_apply]; rw [hsingle_cons 1 ms, hz1]
            · rw [hmul_sum, List.map_map, List.map_map]; congr 1
              exact List.map_congr_left fun ms _ ↦ by
                dsimp only [Function.comp_apply]; rw [hsingle_cons (a + 1) ms, hza1]
          rw [hst_rec, ← List.replicate_succ, ← hpos_one (n + 1), ← hpos_one n,
            pow_succ' c n, smul_add, smul_add, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
            mul_smul_comm, smul_smul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul,
            mul_comm (c ^ n) c, mul_assoc]
          abel
      have hmul := congrArg (invOneSubYT c * ·) hrec
      rw [← mul_assoc, invOneSubYT_mul_one_sub_yt, one_mul, ← mul_assoc, ← mul_assoc, ih] at hmul
      have hsplit : PowerSeries.C (wIdx (a :: us)) =
          PowerSeries.C (hoffmanZ a.val) * PowerSeries.C (wIdx us) := by
        dsimp only [wIdx]; rw [hsingle_cons, PowerSeries.C.map_mul]
      change seriesStuffle (PowerSeries.C (wIdx (a :: us))) (invOneSubYT c) = _
      rw [hmul, hsplit, map_mul, ← mul_assoc]; congr 2
      have hcomm_x : PowerSeries.C (hoffmanX ^ (a.val - 1)) *
            (1 + PowerSeries.C (c • hoffmanX) * PowerSeries.X) =
          (1 + PowerSeries.C (c • hoffmanX) * PowerSeries.X) *
            PowerSeries.C (hoffmanX ^ (a.val - 1)) := by
        rw [mul_add, add_mul, mul_one, one_mul]; congr 1
        rw [← mul_assoc, mul_assoc (PowerSeries.C (c • hoffmanX)), PowerSeries.X_mul, ← mul_assoc,
          ← PowerSeries.C.map_mul, ← PowerSeries.C.map_mul, mul_smul_comm, smul_mul_assoc,
          pow_mul_comm']
      rw [hoffmanZ_def, PowerSeries.C.map_mul, map_mul, PowerSeries.C.map_pow, map_pow,
        ikzStuffleEquiv_C_hoffmanY, ikzStuffleEquiv_C_hoffmanX, ← PowerSeries.C.map_pow]
      calc
        invOneSubYT c * (PowerSeries.C hoffmanY * PowerSeries.C (hoffmanX ^ (a.val - 1))) *
            (1 + PowerSeries.C (c • hoffmanX) * PowerSeries.X)
          = (invOneSubYT c * PowerSeries.C hoffmanY) *
              (PowerSeries.C (hoffmanX ^ (a.val - 1)) *
                (1 + PowerSeries.C (c • hoffmanX) * PowerSeries.X)) := by simp only [mul_assoc]
        _ = (invOneSubYT c * PowerSeries.C hoffmanY) *
              ((1 + PowerSeries.C (c • hoffmanX) * PowerSeries.X) *
                PowerSeries.C (hoffmanX ^ (a.val - 1))) := by rw [hcomm_x]
        _ = _ := by simp only [mul_assoc]
  have hC {h : HoffmanAlgebra} (hh : h ∈ HoffmanOne) :
      seriesStuffle (PowerSeries.C h) (invOneSubYT c) =
        ikzStuffleEquiv c (PowerSeries.C h) * invOneSubYT c := by
    rw [← MonoidAlgebra.sum_coeff_single h, Finsupp.sum, map_sum, map_sum, map_sum,
      LinearMap.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw1 := mem_hoffmanOne_iff.mp hh w (Finsupp.mem_support_iff.mp hw)
    let kw := hoffmanPosIndexEquiv.symm ⟨w, hw1⟩
    have hkw : (hoffmanPosIndexEquiv kw).val = w :=
      congr_arg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨w, hw1⟩)
    rw [show MonoidAlgebra.single w (h.coeff w) =
          h.coeff w • MonoidAlgebra.single (hoffmanPosIndexEquiv kw).val 1 by
        rw [hkw, MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
      powerSeries_C_smul, map_smul, LinearMap.smul_apply, map_smul, smul_mul_assoc, hsingle kw]
  apply PowerSeries.ext; intro n
  rw [coeff_seriesStuffle]
  change _ = (ikzStuffleHom c F * invOneSubYT c).coeff n
  unfold ikzStuffleHom; rw [coeff_hoffmanSeriesEnd_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change _ = (ikzStuffleEquiv c (PowerSeries.C (F.coeff p.1)) * invOneSubYT c).coeff p.2
  rw [← hC (hF p.1), hcoeff_C, coeff_invOneSubYT, map_smul]

/-- **IKZ stuffle identity for $(1 - yt)^{-1}$**:
for $F \in \mathfrak{H}^1[[t]]$, $F * (1 - yt)^{-1} = \Phi_t^*(F) (1 - yt)^{-1}$. -/
theorem seriesStuffle_inv_one_sub_yt {F : PowerSeries HoffmanAlgebra}
    (hF : ∀ n, F.coeff n ∈ HoffmanOne) :
    seriesStuffle F (invOneSubYT 1) = ikzStuffleEquiv 1 F * invOneSubYT 1 :=
  seriesStuffle_invOneSubYT 1 hF

/-- **IKZ stuffle identity for $(1 + yt)^{-1}$**:
for $F \in \mathfrak{H}^1[[t]]$, $F * (1 + yt)^{-1} = \Phi_{-t}^*(F) (1 + yt)^{-1}$. -/
theorem seriesStuffle_inv_one_add_yt {F : PowerSeries HoffmanAlgebra}
    (hF : ∀ n, F.coeff n ∈ HoffmanOne) :
    seriesStuffle F (invOneSubYT (-1)) = ikzStuffleEquiv (-1) F * invOneSubYT (-1) :=
  seriesStuffle_invOneSubYT (-1) hF

end MultipleZeta
