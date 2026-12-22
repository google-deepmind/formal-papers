module

public import PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Defs

import PaperLib.NumberTheory.SiegelShidlovsky.Defs
import TauCeti.NumberTheory.Transcendental.GelfondSchneider.Gelfond.Theorem
import TauCeti.RingTheory.Algebraic.LinearIndependent

/-!
# Linear Forms in Logarithms and Exponential Matrices: Structural Properties and Base Cases

This module establishes the structural equivalences, dimension monotonicity, unconditional
transcendence base cases, and negative separation witnesses for Baker's linear-logarithm
principles, rectangular exponential matrices, and Zilber's Schanuel predimension inequality:

- Arbitrary-index equivalence for homogeneous Baker
  (`AddChar.IsHomogeneousBaker.linearIndependent_iff`, `AddChar.isHomogeneousBaker_iff_forall`),
  implication from inhomogeneous to homogeneous Baker and Hermite–Lindemann transcendence
  (`AddChar.IsInhomogeneousBaker.isHomogeneousBaker`,
  `AddChar.IsInhomogeneousBaker.transcendental_of_mem_algebraicLogs`).
- Symmetry and dimension monotonicity of `AddChar.HasMatrixExponentials`
  (`AddChar.hasMatrixExponentials_comm`, `AddChar.HasMatrixExponentials.mono`,
  `AddChar.HasFourExponentials.hasSixExponentials`,
  `Complex.SixExponentialsProperty.of_fourExponentialsConjecture`).
- Unconditional failure of $(1 \times 2)$ and $(2 \times 1)$ on $(\mathbb{C}, \exp)$
  (`Complex.not_hasMatrixExponentials_one_two`, `Complex.not_hasMatrixExponentials_two_one`), the
  unconditional algebraic two-exponentials theorem from `TauCeti.transcendental_exp_mul`
  (`Complex.exists_transcendental_exp_mul_of_linearIndependent`), and negative separation witnesses
  for the trivial character `1 : AddChar ℂ ℂ` (`Complex.not_isInhomogeneousBaker_one`,
  `Complex.not_isHomogeneousBaker_one`, `Complex.not_hasMatrixExponentials_one`,
  `Complex.not_isSchanuelExp_one`).

## Main declarations

- `AddChar.IsHomogeneousBaker.linearIndependent_iff`, `AddChar.isHomogeneousBaker_iff_forall`,
  `AddChar.IsInhomogeneousBaker.isHomogeneousBaker`,
  `AddChar.IsInhomogeneousBaker.transcendental_of_mem_algebraicLogs`,
  `AddChar.hasMatrixExponentials_comm`, `AddChar.HasMatrixExponentials.mono`,
  `AddChar.HasFourExponentials.hasSixExponentials`,
  `Complex.SixExponentialsProperty.of_fourExponentialsConjecture`: structural equivalences,
  monotonicity, and dimension implications.
- `Complex.not_hasMatrixExponentials_one_two`, `Complex.not_hasMatrixExponentials_two_one`,
  `Complex.exists_transcendental_exp_mul_of_linearIndependent`,
  `Complex.not_isInhomogeneousBaker_one`, `Complex.not_isHomogeneousBaker_one`,
  `Complex.not_hasMatrixExponentials_one`, `Complex.not_isSchanuelExp_one`: unconditional
  counterexamples, algebraic two-exponentials theorem, and negative separation witnesses.
-/

@[expose] public section

/-! ### Structural Equivalences, Monotonicity, and Unconditional Base Cases -/

namespace AddChar

section Structural

variable {F : Type*} [Field F] [CharZero F]

/-- Under `AddChar.IsHomogeneousBaker`, any family (over an arbitrary, possibly infinite index type
`ι`) in `E.algebraicLogs` is linearly independent over `integralClosure ℚ F` if and only if it is
linearly independent over `ℚ`. -/
theorem IsHomogeneousBaker.linearIndependent_iff {E : AddChar F F} (hE : E.IsHomogeneousBaker)
    {ι : Type*} {l : ι → F} (hl : ∀ i, l i ∈ E.algebraicLogs) :
    LinearIndependent (integralClosure ℚ F) l ↔ LinearIndependent ℚ l := by
  refine ⟨fun hbar ↦ hbar.restrict_scalars' ℚ, fun hq ↦ ?_⟩
  rw [linearIndependent_iff_linearIndepOn_finset]
  intro s
  let e : (s : Set ι) ≃ Fin (Fintype.card (s : Set ι)) := Fintype.equivFin (s : Set ι)
  let l' : Fin (Fintype.card (s : Set ι)) → F := fun j ↦ l (e.symm j).val
  have hl' : ∀ j, l' j ∈ E.algebraicLogs := fun j ↦ hl (e.symm j).val
  have hq' : LinearIndependent ℚ l' :=
    (hq.comp Subtype.val Subtype.val_injective).comp e.symm e.symm.injective
  have hbar' : LinearIndependent (integralClosure ℚ F) l' :=
    isHomogeneousBaker_iff.mp hE (Fintype.card (s : Set ι)) l' hl' hq'
  have hcomp : l' ∘ e = fun x : (s : Set ι) ↦ l x.val := by
    ext x
    simp [l']
  rw [LinearIndepOn, ← hcomp]
  exact hbar'.comp e e.injective

/-- Arbitrary-index characterization of `AddChar.IsHomogeneousBaker`: $E$ satisfies Baker's
homogeneous property if and only if linear independence over `integralClosure ℚ F` and over `ℚ`
coincide for every `ι`-indexed family in `E.algebraicLogs`. -/
theorem isHomogeneousBaker_iff_forall {E : AddChar F F} :
    E.IsHomogeneousBaker ↔
      ∀ (ι : Type*) (l : ι → F), (∀ i, l i ∈ E.algebraicLogs) →
        (LinearIndependent (integralClosure ℚ F) l ↔ LinearIndependent ℚ l) := by
  refine ⟨fun hE ι l hl ↦ hE.linearIndependent_iff hl, fun hall ↦ ?_⟩
  rw [isHomogeneousBaker_iff]
  intro n l hl hq
  exact (hall (ULift (Fin n)) (l ∘ ULift.down) (fun i ↦ hl i.down)).mpr
    (hq.comp ULift.down ULift.down_injective) |>.comp ULift.up ULift.up_injective

/-- Baker's inhomogeneous linear-logarithm property implies Baker's homogeneous linear-logarithm
property by restricting from `Option (Fin n)` to `some`. -/
theorem IsInhomogeneousBaker.isHomogeneousBaker {E : AddChar F F}
    (hE : E.IsInhomogeneousBaker) : E.IsHomogeneousBaker := by
  rw [isHomogeneousBaker_iff]
  intro n l hl hq
  have haug := isInhomogeneousBaker_iff.mp hE n l hl hq
  exact haug.comp Option.some (Option.some_injective (Fin n))

/-- Baker's inhomogeneous linear-logarithm property implies the Hermite–Lindemann property: every
nonzero element $l \in \mathcal{L}_E$ is transcendental over $\mathbb{Q}$. -/
theorem IsInhomogeneousBaker.transcendental_of_mem_algebraicLogs {E : AddChar F F}
    (hE : E.IsInhomogeneousBaker) {l : F} (hl : l ∈ E.algebraicLogs) (hl0 : l ≠ 0) :
    Transcendental ℚ l := by
  intro halg
  have hli_q : LinearIndependent ℚ (fun _ : Fin 1 ↦ l) :=
    LinearIndependent.of_subsingleton (0 : Fin 1) hl0
  have haug := isInhomogeneousBaker_iff.mp hE 1 (fun _ ↦ l) (fun _ ↦ hl) hli_q
  let lbar : integralClosure ℚ F := ⟨l, halg.isIntegral⟩
  let c : Option (Fin 1) → integralClosure ℚ F := fun o ↦ Option.elim o (-lbar) (fun _ ↦ 1)
  have hsum : ∑ o : Option (Fin 1), c o • Option.elim o (1 : F) (fun _ ↦ l) = 0 := by
    simp [Fintype.sum_option, c, Subalgebra.smul_def, lbar]
  have hc_some : c (some 0) = 0 := Fintype.linearIndependent_iff.mp haug c hsum (some 0)
  exact one_ne_zero hc_some

/-- Symmetry of the rectangular $(r \times c)$-exponentials property under transposing rows and
columns. -/
theorem hasMatrixExponentials_comm {E : AddChar F F} {r c : ℕ} :
    E.HasMatrixExponentials r c ↔ E.HasMatrixExponentials c r := by
  have haux : ∀ {a b : ℕ}, E.HasMatrixExponentials a b → E.HasMatrixExponentials b a := by
    intro a b hab x y hx hy
    obtain ⟨k, j, htr⟩ := hasMatrixExponentials_iff.mp hab y x hy hx
    refine ⟨j, k, ?_⟩
    rwa [mul_comm]
  exact ⟨haux, haux⟩

/-- Monotonicity of `AddChar.HasMatrixExponentials` in both matrix dimensions: if $r \le r'$ and
$c \le c'$, then the $(r \times c)$-exponentials property implies the $(r' \times c')$-exponentials
property. -/
theorem HasMatrixExponentials.mono {E : AddChar F F} {r c r' c' : ℕ}
    (hr : r ≤ r') (hc : c ≤ c') (hE : E.HasMatrixExponentials r c) :
    E.HasMatrixExponentials r' c' := by
  rw [hasMatrixExponentials_iff] at hE ⊢
  intro x y hx hy
  have hx' : LinearIndependent ℚ (x ∘ Fin.castLE hr) :=
    hx.comp (Fin.castLE hr) (Fin.castLE_injective hr)
  have hy' : LinearIndependent ℚ (y ∘ Fin.castLE hc) :=
    hy.comp (Fin.castLE hc) (Fin.castLE_injective hc)
  obtain ⟨j, k, htr⟩ := hE (x ∘ Fin.castLE hr) (y ∘ Fin.castLE hc) hx' hy'
  exact ⟨Fin.castLE hr j, Fin.castLE hc k, htr⟩

/-- The four exponentials property $(2 \times 2)$ implies the six exponentials property
$(2 \times 3)$. -/
theorem HasFourExponentials.hasSixExponentials {E : AddChar F F}
    (hE : E.HasFourExponentials) : E.HasSixExponentials :=
  hasSixExponentials_iff.mpr ((hasFourExponentials_iff.mp hE).mono le_rfl (by omega))

end Structural

end AddChar

namespace Complex

/-- On $(\mathbb{C}, \exp)$, the four exponentials conjecture implies Lang's six exponentials
property. -/
theorem SixExponentialsProperty.of_fourExponentialsConjecture
    (h : FourExponentialsConjecture) : SixExponentialsProperty :=
  sixExponentialsProperty_iff.mpr (fourExponentialsConjecture_iff.mp h).hasSixExponentials

private lemma log_three_div_log_two_ne_ratCast (q : ℚ) :
    ((Real.log 3 / Real.log 2 : ℝ) : ℂ) ≠ q := by
  intro hq
  have hqR : Real.log 3 / Real.log 2 = (q : ℝ) := Complex.ofReal_injective (by simpa using hq)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hq_pos : (0 : ℚ) < q := by
    have hpos : (0 : ℝ) < (q : ℝ) := hqR ▸ div_pos hlog3_pos hlog2_pos
    exact Rat.cast_pos.mp hpos
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  lift q.num to ℕ using hnum_pos.le with m hm
  have hm_pos : 0 < m := by omega
  have hmul : (q.den : ℝ) * Real.log 3 = (m : ℝ) * Real.log 2 := by
    have h1 : Real.log 3 = (q : ℝ) * Real.log 2 := (div_eq_iff hlog2_pos.ne').mp hqR
    have hq_num : ((q * q.den : ℚ) : ℝ) = (m : ℝ) := by
      rw [Rat.mul_den_eq_num, ← hm]
      norm_cast
    calc (q.den : ℝ) * Real.log 3
      _ = ((q * q.den : ℚ) : ℝ) * Real.log 2 := by rw [h1]; push_cast; ring
      _ = (m : ℝ) * Real.log 2 := by rw [hq_num]
  have hexp : (3 : ℝ) ^ q.den = (2 : ℝ) ^ m := by
    have he1 : Real.exp ((q.den : ℝ) * Real.log 3) = (3 : ℝ) ^ q.den := by
      rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    have he2 : Real.exp ((m : ℝ) * Real.log 2) = (2 : ℝ) ^ m := by
      rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    rw [← he1, ← he2, hmul]
  have hnat : 3 ^ q.den = 2 ^ m := by exact_mod_cast hexp
  have hdvd : 2 ∣ 3 ^ q.den := by
    rw [hnat]
    exact dvd_pow_self 2 hm_pos.ne'
  have h23 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd
  omega

/-- Unconditional failure of the $(1 \times 2)$-exponentials property on $(\mathbb{C}, \exp)$,
witnessed by $x = (\log 2)$ and $y = (1, \log 3 / \log 2)$ with $\exp(x_1 y_1) = 2$ and
$\exp(x_1 y_2) = 3$. -/
theorem not_hasMatrixExponentials_one_two : ¬ expAddChar.HasMatrixExponentials 1 2 := by
  rw [AddChar.hasMatrixExponentials_iff]
  push Not
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let x : Fin 1 → ℂ := ![(Real.log 2 : ℂ)]
  let y : Fin 2 → ℂ := ![(1 : ℂ), ((Real.log 3 / Real.log 2 : ℝ) : ℂ)]
  refine ⟨x, y, ?_, ?_, ?_⟩
  · refine LinearIndependent.of_subsingleton (0 : Fin 1) ?_
    exact Complex.ofReal_ne_zero.mpr hlog2_pos.ne'
  · rw [LinearIndependent.pair_iff' one_ne_zero]
    intro q hq
    exact log_three_div_log_two_ne_ratCast q (by simpa [Rat.smul_def] using hq.symm)
  · intro j k
    fin_cases j
    fin_cases k
    · change IsAlgebraic ℚ (Complex.exp ((Real.log 2 : ℂ) * 1))
      rw [mul_one, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      simpa using isAlgebraic_natCast (R := ℚ) (A := ℂ) 2
    · change IsAlgebraic ℚ
        (Complex.exp ((Real.log 2 : ℂ) * ((Real.log 3 / Real.log 2 : ℝ) : ℂ)))
      have hprod : (Real.log 2 : ℂ) * ((Real.log 3 / Real.log 2 : ℝ) : ℂ) = (Real.log 3 : ℂ) := by
        rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hlog2_pos.ne']
      rw [hprod, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      simpa using isAlgebraic_natCast (R := ℚ) (A := ℂ) 3

/-- Unconditional failure of the $(2 \times 1)$-exponentials property on $(\mathbb{C}, \exp)$. -/
theorem not_hasMatrixExponentials_two_one : ¬ expAddChar.HasMatrixExponentials 2 1 := by
  rw [AddChar.hasMatrixExponentials_comm]
  exact not_hasMatrixExponentials_one_two

private lemma div_ne_ratCast_of_linearIndependent {v : Fin 2 → ℂ} (hv : LinearIndependent ℚ v)
    (q : ℚ) : (q : ℂ) ≠ v 1 / v 0 := by
  intro hq
  have hv0 : v 0 ≠ 0 := hv.ne_zero (0 : Fin 2)
  have hv1_eq : q • v 0 = v 1 := by
    have hdiv : v 1 / v 0 = (q : ℂ) := hq.symm
    rw [div_eq_iff hv0] at hdiv
    rw [Rat.smul_def, hdiv]
  have hpair : LinearIndependent ℚ ![v 0, v 1] := by
    convert hv; ext i; fin_cases i <;> rfl
  exact (LinearIndependent.pair_iff' hv0).mp hpair q hv1_eq

/-- **Algebraic two-exponentials theorem**: for every nonzero $x_1 \in \mathbb{C}$ and every
$\mathbb{Q}$-linearly independent pair $y : \mathrm{Fin}\,2 \to \mathbb{C}$ whose entries are
algebraic over $\mathbb{Q}$, at least one of $\exp(x_1 y_0)$ and $\exp(x_1 y_1)$ is transcendental
over $\mathbb{Q}$. -/
theorem exists_transcendental_exp_mul_of_linearIndependent {x₁ : ℂ} {y : Fin 2 → ℂ}
    (hx₁ : x₁ ≠ 0) (hy_alg : ∀ k, IsAlgebraic ℚ (y k)) (hy_li : LinearIndependent ℚ y) :
    ∃ k : Fin 2, Transcendental ℚ (Complex.exp (x₁ * y k)) := by
  by_contra! halg
  have hy0_ne : y 0 ≠ 0 := hy_li.ne_zero (0 : Fin 2)
  have hx₁y0_ne : x₁ * y 0 ≠ 0 := mul_ne_zero hx₁ hy0_ne
  let β : ℂ := y 1 / y 0
  have hβ_alg : IsAlgebraic ℚ β := by
    change IsAlgebraic ℚ (y 1 / y 0)
    rw [div_eq_mul_inv]
    exact (hy_alg 1).mul (hy_alg 0).inv
  have hβ_irr : ∀ q : ℚ, β ≠ q := fun q hq ↦
    div_ne_ratCast_of_linearIndependent hy_li q hq.symm
  have hmul_eq : β * (x₁ * y 0) = x₁ * y 1 := by
    dsimp only [β]
    calc y 1 / y 0 * (x₁ * y 0)
      _ = x₁ * (y 1 / y 0 * y 0) := by ring
      _ = x₁ * y 1 := by rw [div_mul_cancel₀ _ hy0_ne]
  have htrans := TauCeti.transcendental_exp_mul hx₁y0_ne (halg 0) hβ_alg hβ_irr
  rw [hmul_eq] at htrans
  exact htrans (halg 1)

/-- Negative witness on $\mathbb{C}$: the trivial additive character `1 : AddChar ℂ ℂ` fails
Baker's inhomogeneous linear-logarithm property. -/
theorem not_isInhomogeneousBaker_one : ¬ (1 : AddChar ℂ ℂ).IsInhomogeneousBaker := by
  intro hB
  have h1_mem : (1 : ℂ) ∈ (1 : AddChar ℂ ℂ).algebraicLogs := by
    rw [AddChar.mem_algebraicLogs, one_apply]
    exact isAlgebraic_one
  exact hB.transcendental_of_mem_algebraicLogs h1_mem one_ne_zero isAlgebraic_one

/-- Negative witness on $\mathbb{C}$: the trivial additive character `1 : AddChar ℂ ℂ` fails
Baker's homogeneous linear-logarithm property, witnessed by $(1, i)$. -/
theorem not_isHomogeneousBaker_one : ¬ (1 : AddChar ℂ ℂ).IsHomogeneousBaker := by
  rw [AddChar.isHomogeneousBaker_iff]
  push Not
  refine ⟨2, ![(1 : ℂ), Complex.I], ?_, ?_, ?_⟩
  · intro j
    rw [AddChar.mem_algebraicLogs, one_apply]
    exact isAlgebraic_one
  · rw [LinearIndependent.pair_iff' one_ne_zero]
    intro q hq
    have him := congrArg Complex.im hq
    simp [Rat.smul_def] at him
  · intro hbar
    have hI_int : IsIntegral ℚ Complex.I := by
      refine ⟨Polynomial.X ^ 2 + 1, ?_, by simp⟩
      monicity!
    let I_bar : integralClosure ℚ ℂ := ⟨Complex.I, hI_int⟩
    let c : Fin 2 → integralClosure ℚ ℂ := ![-I_bar, 1]
    have hsum : ∑ j : Fin 2, c j • (![(1 : ℂ), Complex.I] j) = 0 := by
      simp [Fin.sum_univ_two, c, Subalgebra.smul_def, I_bar]
    have hc1 : c 1 = 0 := Fintype.linearIndependent_iff.mp hbar c hsum 1
    exact one_ne_zero hc1

/-- Negative witness on $\mathbb{C}$: for all dimensions $r, c \in \mathbb{N}$, the trivial additive
character `1 : AddChar ℂ ℂ` fails the $(r \times c)$-exponentials property, witnessed by powers of
$\pi$. -/
theorem not_hasMatrixExponentials_one (r c : ℕ) :
    ¬ (1 : AddChar ℂ ℂ).HasMatrixExponentials r c := by
  rw [AddChar.hasMatrixExponentials_iff]
  push Not
  refine ⟨fun j : Fin r ↦ (Real.pi : ℂ) ^ (j : ℕ), fun k : Fin c ↦ (Real.pi : ℂ) ^ (k : ℕ),
    transcendental_rat_pi.linearIndependent_pow.comp _ Fin.val_injective,
    transcendental_rat_pi.linearIndependent_pow.comp _ Fin.val_injective, fun _ _ ↦ ?_⟩
  rw [one_apply]
  exact isAlgebraic_one

/-- Negative witness on $\mathbb{C}$: the trivial additive character `1 : AddChar ℂ ℂ` fails
Schanuel's predimension inequality `AddChar.IsSchanuelExp`. -/
theorem not_isSchanuelExp_one : ¬ (1 : AddChar ℂ ℂ).IsSchanuelExp := by
  intro hS
  let A : Submodule ℚ ℂ := Submodule.span ℚ {(1 : ℂ)}
  have hA_fg : A.FG := Submodule.fg_span (Set.finite_singleton _)
  have h0 := AddChar.isSchanuelExp_iff.mp hS ⟨A, hA_fg⟩
  have hexp0 : (1 : AddChar ℂ ℂ).expTrdegNat ⟨A, hA_fg⟩ = 0 := by
    rw [← Nat.cast_inj (R := Cardinal), (1 : AddChar ℂ ℂ).cast_expTrdegNat, Nat.cast_zero]
    have hbot : (1 : AddChar ℂ ℂ).expField A = ⊥ := by
      rw [eq_bot_iff, (1 : AddChar ℂ ℂ).expField_def, IntermediateField.adjoin_le_iff]
      rintro z (hz | ⟨a, _, rfl⟩)
      · rcases Submodule.mem_span_singleton.mp hz with ⟨q, rfl⟩
        rw [Rat.smul_def, mul_one]
        exact (⊥ : IntermediateField ℚ ℂ).algebraMap_mem q
      · rw [one_apply]
        exact one_mem ⊥
    rw [hbot]
    have : Algebra.IsAlgebraic ℚ (⊥ : IntermediateField ℚ ℂ) := ⟨fun x ↦ by
      rcases IntermediateField.mem_bot.mp x.property with ⟨q, hq⟩
      exact (Subtype.ext hq.symm : x = algebraMap ℚ _ q) ▸ isAlgebraic_algebraMap q⟩
    exact trdeg_eq_zero
  have hdim1 : Submodule.fgDimNat ⟨A, hA_fg⟩ = 1 := by
    change Module.finrank ℚ A = 1
    have hli : LinearIndependent ℚ (fun _ : Fin 1 ↦ (1 : ℂ)) :=
      LinearIndependent.of_subsingleton (0 : Fin 1) one_ne_zero
    have hspan : Submodule.span ℚ (Set.range fun _ : Fin 1 ↦ (1 : ℂ)) = A := by
      congr 1
      ext z
      simp
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  rw [AddChar.zilberPredim_def, hexp0, hdim1] at h0
  omega

end Complex
