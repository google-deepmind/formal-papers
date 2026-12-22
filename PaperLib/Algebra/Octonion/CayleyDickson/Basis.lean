module

public import PaperLib.Algebra.Octonion.CayleyDickson.Tower

/-!
# Binary Basis, XOR Multiplication Table, and Diagonal Norm of the Cayley–Dickson Tower

This module constructs the canonical ordered `R`-basis `(e_i)_{0 ≤ i < 2 ^ t}` of the iterated
Cayley–Dickson algebra `PaperLib.CayleyDickson.Tower R t γ` and establishes its multiplicative and
quadratic-form structure:

1. **Canonical binary basis (`Tower.basis`)**:
   - `Tower.basis : Module.Basis (Fin (2 ^ t)) R (Tower R t γ)`, `Module.Free`, `Module.Finite`,
     `Tower.finrank_eq : Module.finrank R (Tower R t γ) = 2 ^ t`.
   - Recursive decomposition `Tower.basis_apply_lt` (`e_i = inl (e_i)` for `i < 2 ^ t`) and
     `Tower.basis_apply_ge` (`e_{2^t + j} = inr (e_j)`), `Tower.basis_zero`,
     `Tower.star_basis_zero`, `Tower.star_basis_of_pos`, `Tower.snocEquiv_basis_lt`,
     `Tower.snocEquiv_basis_ge`, and trace coordinate extraction
     `Tower.cdTrace_eq_two_mul_repr_zero`.
2. **XOR basis multiplication table (`Tower.basisMulCoeff`, `Tower.basis_mul`)**:
   - `Tower.basis_mul`: `e_i * e_j = basisMulCoeff γ i j • e_{i ^^^ j}` via bitwise XOR.
   - Unit preservation `Tower.isUnit_basisMulCoeff`, square law `Tower.basis_sq`, `-1`
     specialization `Tower.basisMulCoeff_self_neg_one`, and characteristic-free anticommutativity
     `Tower.basis_mul_anticomm` for distinct imaginary basis elements `e_i, e_j` (`0 < i, j`).
3. **Diagonal norm formula and division criterion (`Tower.basisNormWeight`)**:
   - `Tower.cdNorm_eq_sum_basisNormWeight`: `cdNorm x = ∑ i, basisNormWeight γ i * x_i ^ 2`,
     specializing to `Tower.cdNorm_eq_sum_sq_of_neg_one` when `γ_k = -1`.
   - Schafer's finite-dimensional division characterization
     `Tower.isDivisionRing_iff_noZeroDivisors` over any field `K`.

## Main declarations

- `PaperLib.CayleyDickson.Tower.basis`, `PaperLib.CayleyDickson.Tower.finrank_eq`,
  `PaperLib.CayleyDickson.Tower.basis_apply_lt`, `PaperLib.CayleyDickson.Tower.basis_apply_ge`,
  `PaperLib.CayleyDickson.Tower.basis_zero`, `PaperLib.CayleyDickson.Tower.star_basis_zero`,
  `PaperLib.CayleyDickson.Tower.star_basis_of_pos`,
  `PaperLib.CayleyDickson.Tower.cdTrace_eq_two_mul_repr_zero`
- `PaperLib.CayleyDickson.Tower.basisMulCoeff`,
  `PaperLib.CayleyDickson.Tower.isUnit_basisMulCoeff`,
  `PaperLib.CayleyDickson.Tower.basisMulCoeff_self_neg_one`,
  `PaperLib.CayleyDickson.Tower.basis_mul`, `PaperLib.CayleyDickson.Tower.basis_sq`,
  `PaperLib.CayleyDickson.Tower.basis_mul_anticomm`
- `PaperLib.CayleyDickson.Tower.basisNormWeight`,
  `PaperLib.CayleyDickson.Tower.basisNormWeight_neg_one`,
  `PaperLib.CayleyDickson.Tower.cdNorm_eq_sum_basisNormWeight`,
  `PaperLib.CayleyDickson.Tower.cdNorm_basis`,
  `PaperLib.CayleyDickson.Tower.cdNorm_eq_sum_sq_of_neg_one`,
  `PaperLib.CayleyDickson.Tower.isDivisionRing_iff_noZeroDivisors`

## References

- R. D. Schafer, *On the algebras formed by the Cayley--Dickson process*, Amer. J. Math. **76**
  (1954), 435--446. DOI: `10.2307/2372583`.
- R. Brown, *On generalized Cayley--Dickson algebras*, Pacific J. Math. **20** (1967),
  415--422. DOI: `10.2140/pjm.1967.20.415`.
- J. C. Baez, *The octonions*, Bull. Amer. Math. Soc. **39** (2002), 145--205.
  DOI: `10.1090/s0273-0979-01-00934-x`.
- T. A. Springer and F. D. Veldkamp, *Octonions, Jordan Algebras and Exceptional Groups*,
  Springer Monographs in Mathematics, Springer, 2000. DOI: `10.1007/978-3-662-12622-6`.
- W. Scharlau, *Quadratic and Hermitian Forms*, Grundlehren der mathematischen Wissenschaften
  **270**, Springer, 1985. DOI: `10.1007/978-3-642-69971-9`.
* Cristina Flaut, Diana Savin, *Some remarks regarding l elements defined in algebras obtained
  by the Cayley-Dickson process*, arXiv:1807.05601 (2018) (source licensed under CC BY 4.0).
-/

namespace PaperLib

public section

namespace CayleyDickson.Tower

/-! ### 1. Canonical binary basis and free rank -/

section BasisAndFiniteness

variable (R : Type*) [CommRing R]

/-- Canonical index equivalence `Fin (2 ^ t) ⊕ Fin (2 ^ t) ≃ Fin (2 ^ (t + 1))` splitting the
`(t + 1)`-step basis into lower and upper halves. -/
@[expose] def succIdxEquiv (t : ℕ) : Fin (2 ^ t) ⊕ Fin (2 ^ t) ≃ Fin (2 ^ (t + 1)) :=
  finSumFinEquiv.trans (finCongr (by ring : 2 ^ t + 2 ^ t = 2 ^ (t + 1)))

/-- The canonical ordered `R`-module basis `(e_i)_{0 ≤ i < 2 ^ t}` of `Tower R t γ`. -/
@[expose] noncomputable def basis :
    ∀ {t : ℕ} (γ : Fin t → R), Module.Basis (Fin (2 ^ t)) R (Tower R t γ)
  | 0, γ =>
    ((Module.Basis.singleton (Fin 1) R).reindex (finCongr (pow_zero 2).symm)).map
      (zeroLinearEquiv R γ).symm
  | t + 1, γ =>
    let b := basis (Fin.init γ)
    ((b.prod b).reindex (succIdxEquiv t)).map (succLinearEquiv R γ).symm

/-- `Tower R t γ` is a free `R`-module. -/
instance instModuleFree {t : ℕ} (γ : Fin t → R) : Module.Free R (Tower R t γ) :=
  Module.Free.of_basis (basis R γ)

/-- `Tower R t γ` is a finite `R`-module. -/
instance instModuleFinite {t : ℕ} (γ : Fin t → R) : Module.Finite R (Tower R t γ) :=
  Module.Finite.of_basis (basis R γ)

/-- Over any commutative ring `R` satisfying `StrongRankCondition R`, `Tower R t γ` has free
`R`-rank `2 ^ t`. -/
theorem finrank_eq [StrongRankCondition R] {t : ℕ} (γ : Fin t → R) :
    Module.finrank R (Tower R t γ) = 2 ^ t := by
  rw [Module.finrank_eq_card_basis (basis R γ), Fintype.card_fin]

variable {R}

/-- Lower-half evaluation of `Tower.basis`: for `i < 2 ^ t`, `e_i = inl (e_i)`. -/
@[grind =] theorem basis_apply_lt {t : ℕ} (γ : Fin (t + 1) → R) {i : Fin (2 ^ (t + 1))}
    (hi : (i : ℕ) < 2 ^ t) :
    basis R γ i = inl R γ (basis R (Fin.init γ) ⟨i.val, hi⟩) := by
  dsimp only [basis]
  rw [Module.Basis.map_apply, Module.Basis.reindex_apply]
  have hfin : (succIdxEquiv t).symm i = Sum.inl ⟨i.val, hi⟩ := by
    apply (succIdxEquiv t).injective
    rw [Equiv.apply_symm_apply]
    ext
    simp [succIdxEquiv]
  rw [hfin, Module.Basis.prod_apply]
  rfl

/-- Upper-half evaluation of `Tower.basis`: for `2 ^ t ≤ i`, `e_{2 ^ t + j} = inr (e_j)`. -/
@[grind =] theorem basis_apply_ge {t : ℕ} (γ : Fin (t + 1) → R) {i : Fin (2 ^ (t + 1))}
    (hi : 2 ^ t ≤ (i : ℕ)) :
    basis R γ i = inr R γ (basis R (Fin.init γ) ⟨i.val - 2 ^ t, by omega⟩) := by
  dsimp only [basis]
  rw [Module.Basis.map_apply, Module.Basis.reindex_apply]
  have hfin : (succIdxEquiv t).symm i = Sum.inr ⟨i.val - 2 ^ t, by omega⟩ := by
    apply (succIdxEquiv t).injective
    rw [Equiv.apply_symm_apply]
    ext
    simp [succIdxEquiv]
    omega
  rw [hfin, Module.Basis.prod_apply]
  rfl

/-- At `t = 0`, the unique basis vector `e_0` is `1`. -/
@[grind =] theorem basis_zero_step (γ : Fin 0 → R) (i : Fin (2 ^ 0)) :
    basis R γ i = 1 := by
  dsimp only [basis]
  rw [Module.Basis.map_apply, Module.Basis.reindex_apply, Module.Basis.singleton_apply]
  apply (zeroEquivBase R γ).injective
  simp

/-- The zeroth basis vector `e_0` equals `1` in `Tower R t γ` for every `t`. -/
@[simp, grind =] theorem basis_zero {t : ℕ} (γ : Fin t → R) :
    basis R γ 0 = 1 := by
  induction t with
  | zero => exact basis_zero_step γ 0
  | succ t ih =>
    have hlt : ((0 : Fin (2 ^ (t + 1))) : ℕ) < 2 ^ t := by simp
    rw [basis_apply_lt γ hlt]
    change inl R γ (basis R (Fin.init γ) 0) = 1
    rw [ih, map_one]

/-- The involution `star` fixes `e_0`. -/
@[grind =] theorem star_basis_zero {t : ℕ} (γ : Fin t → R) :
    star (basis R γ 0) = basis R γ 0 := by
  rw [basis_zero, star_one]

/-- The involution `star` negates every basis vector `e_i` with `0 < i`. -/
@[simp, grind =] theorem star_basis_of_pos {t : ℕ} (γ : Fin t → R) {i : Fin (2 ^ t)}
    (hi : 0 < (i : ℕ)) : star (basis R γ i) = -basis R γ i := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hlt : (i : ℕ) < 2 ^ t
    · rw [basis_apply_lt γ hlt, star_inl, ih (Fin.init γ) hi, map_neg]
    · have hge : 2 ^ t ≤ (i : ℕ) := Nat.le_of_not_lt hlt
      rw [basis_apply_ge γ hge, star_inr]

/-- General involution formula for `basis R γ i`. -/
theorem star_basis {t : ℕ} (γ : Fin t → R) (i : Fin (2 ^ t)) :
    star (basis R γ i) = if (i : ℕ) = 0 then basis R γ i else -basis R γ i := by
  split_ifs with h0
  · have hi : i = 0 := Fin.ext (by simp [h0])
    subst hi
    exact star_basis_zero γ
  · exact star_basis_of_pos γ (Nat.pos_of_ne_zero h0)

@[grind =] theorem castParam_basis {t : ℕ} {γ₁ γ₂ : Fin t → R} (h : γ₁ = γ₂) (i : Fin (2 ^ t)) :
    castParam R h (basis R γ₁ i) = basis R γ₂ i := by
  subst h; rfl

@[grind =] theorem snocEquiv_basis_lt {t : ℕ} (γ : Fin t → R) (v : R) {i : Fin (2 ^ (t + 1))}
    (hi : (i : ℕ) < 2 ^ t) :
    snocEquiv R γ v (basis R (Fin.snoc γ v) i) = Double.inl (basis R γ ⟨i.val, hi⟩) := by
  rw [basis_apply_lt (Fin.snoc γ v) hi]
  apply Double.ext
  · simp [castParam_basis]
  · simp

@[grind =] theorem snocEquiv_basis_ge {t : ℕ} (γ : Fin t → R) (v : R) {i : Fin (2 ^ (t + 1))}
    (hi : 2 ^ t ≤ (i : ℕ)) :
    snocEquiv R γ v (basis R (Fin.snoc γ v) i) =
      Double.inr (basis R γ ⟨i.val - 2 ^ t, by omega⟩) := by
  rw [basis_apply_ge (Fin.snoc γ v) hi]
  apply Double.ext
  · simp
  · simp [castParam_basis]

/-- Coordinate extraction `repr x 0` from `cdTrace` via `cdTrace x = 2 * repr x 0`. -/
theorem cdTrace_eq_two_mul_repr_zero {t : ℕ} (γ : Fin t → R) (x : Tower R t γ) :
    cdTrace x = 2 * ((basis R γ).repr x 0) := by
  rw [← cdTraceLinearMap_apply]
  conv_lhs => rw [← (basis R γ).sum_repr x]
  rw [map_sum]
  have hterm (i : Fin (2 ^ t)) :
      cdTraceLinearMap R γ (((basis R γ).repr x i) • basis R γ i) =
        if i = 0 then 2 * ((basis R γ).repr x i) else 0 := by
    rw [cdTraceLinearMap_apply, cdTrace_smul]
    split_ifs with h0
    · subst h0
      rw [basis_zero, cdTrace_one, mul_comm]
    · have hi : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun hz ↦ h0 (Fin.ext (by simp [hz]))
      have htr0 : cdTrace (basis R γ i) = 0 := by
        have hst : basis R γ i + star (basis R γ i) = 0 := by
          rw [star_basis_of_pos γ hi, add_neg_cancel]
        have hs : cdTrace (basis R γ i) • basis R γ 0 = 0 := by
          rw [basis_zero, ← self_add_star_eq_cdTrace, hst]
        have h1 := congrArg (fun z ↦ (basis R γ).repr z 0) hs
        rw [map_smul, (basis R γ).repr.map_zero, zero_apply, Module.Basis.repr_self,
          Finsupp.smul_single, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h1
        exact h1
      rw [htr0, mul_zero]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end BasisAndFiniteness

/-! ### 2. Bitwise-XOR basis multiplication table -/

section XORMultiplication

variable {R : Type*} [CommRing R]

private lemma testBit_two_pow_add {n x k : ℕ} (hx : x < 2 ^ n) :
    (2 ^ n + x).testBit k = (decide (k = n) || x.testBit k) := by
  have h1 : 2 ^ n + x = 2 ^ n ||| x := by
    rw [← Nat.mul_one (2 ^ n), Nat.two_pow_add_eq_or_of_lt hx]
  rw [h1, Nat.testBit_or, Nat.testBit_two_pow]
  simp [eq_comm]

private lemma xor_lt_two_pow_add {n i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    i ^^^ (2 ^ n + j) = 2 ^ n + (i ^^^ j) := by
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  have hij : i ^^^ j < 2 ^ n := Nat.xor_lt_two_pow hi hj
  rw [Nat.testBit_xor, testBit_two_pow_add hj, testBit_two_pow_add hij, Nat.testBit_xor]
  by_cases hkn : k = n
  · subst hkn
    simp [Nat.testBit_lt_two_pow hi]
  · simp [hkn]

private lemma xor_two_pow_add_lt {n i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    (2 ^ n + i) ^^^ j = 2 ^ n + (i ^^^ j) := by
  rw [Nat.xor_comm, xor_lt_two_pow_add hj hi, Nat.xor_comm]

private lemma xor_two_pow_add_two_pow_add {n i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    (2 ^ n + i) ^^^ (2 ^ n + j) = i ^^^ j := by
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  rw [Nat.testBit_xor, testBit_two_pow_add hi, testBit_two_pow_add hj, Nat.testBit_xor]
  by_cases hkn : k = n
  · subst hkn
    simp [Nat.testBit_lt_two_pow hi, Nat.testBit_lt_two_pow hj]
  · simp [hkn]

private lemma eq_of_xor_eq_zero {i j : ℕ} (h : i ^^^ j = 0) : i = j := by
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  have hk := congrArg (fun n ↦ n.testBit k) h
  rw [Nat.testBit_xor, Nat.zero_testBit] at hk
  cases hi : i.testBit k <;> cases hj : j.testBit k <;> simp_all

/-- Sign-and-parameter monomial coefficient `σ_t(i, j)` for the binary basis multiplication law
`e_i * e_j = σ_t(i, j) • e_{i ^^^ j}` in `Tower R t γ`. -/
@[expose] def basisMulCoeff : ∀ {t : ℕ}, (Fin t → R) → ℕ → ℕ → R
  | 0, _, _, _ => 1
  | t + 1, γ, i, j =>
    if i < 2 ^ t then
      if j < 2 ^ t then
        basisMulCoeff (Fin.init γ) i j
      else
        basisMulCoeff (Fin.init γ) (j - 2 ^ t) i
    else
      if j < 2 ^ t then
        (if j = 0 then (1 : R) else -1) * basisMulCoeff (Fin.init γ) (i - 2 ^ t) j
      else
        γ (Fin.last t) * (if j - 2 ^ t = 0 then (1 : R) else -1) *
          basisMulCoeff (Fin.init γ) (j - 2 ^ t) (i - 2 ^ t)

/-- Whenever every doubling parameter `γ k` is a unit in `R`, every basis multiplication
coefficient `basisMulCoeff γ i j` is a unit in `R`. -/
theorem isUnit_basisMulCoeff {t : ℕ} {γ : Fin t → R} (hγ : ∀ k : Fin t, IsUnit (γ k))
    (i j : ℕ) : IsUnit (basisMulCoeff γ i j) := by
  induction t generalizing i j with
  | zero => exact isUnit_one
  | succ t ih =>
    have ihInit := ih (fun k ↦ hγ k.castSucc)
    dsimp only [basisMulCoeff]
    split_ifs with hi hj hjn hj2
    · exact ihInit i j
    · exact ihInit (j - 2 ^ t) i
    · exact isUnit_one.mul (ihInit (i - 2 ^ t) j)
    · exact isUnit_one.neg.mul (ihInit (i - 2 ^ t) j)
    · exact ((hγ (Fin.last t)).mul isUnit_one).mul (ihInit (j - 2 ^ t) (i - 2 ^ t))
    · exact ((hγ (Fin.last t)).mul isUnit_one.neg).mul (ihInit (j - 2 ^ t) (i - 2 ^ t))

private lemma basisMulCoeff_zero_zero {t : ℕ} (γ : Fin t → R) :
    basisMulCoeff γ 0 0 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [basisMulCoeff]
    simp only [Nat.two_pow_pos t, ↓reduceIte]
    exact ih (Fin.init γ)

/-- When `γ_k = -1` for every `k`, every nonzero basis vector `e_i` has square coefficient `-1`. -/
theorem basisMulCoeff_self_neg_one {t : ℕ} {γ : Fin t → R} (hγ : ∀ k : Fin t, γ k = -1)
    {i : ℕ} (hi0 : 0 < i) (hit : i < 2 ^ t) : basisMulCoeff γ i i = -1 := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    have ihInit : ∀ {k : ℕ}, 0 < k → k < 2 ^ t → basisMulCoeff (Fin.init γ) k k = -1 :=
      fun hk0 hkt ↦ ih (fun j ↦ hγ j.castSucc) hk0 hkt
    dsimp only [basisMulCoeff]
    by_cases hlt : i < 2 ^ t
    · simp only [hlt, ↓reduceIte]
      exact ihInit hi0 hlt
    · simp only [hlt, ↓reduceIte]
      by_cases hsub : i - 2 ^ t = 0
      · simp only [hsub, ↓reduceIte, hγ (Fin.last t), basisMulCoeff_zero_zero]
        ring
      · have hpos : 0 < i - 2 ^ t := Nat.pos_of_ne_zero hsub
        have hlt' : i - 2 ^ t < 2 ^ t := by
          have : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
          omega
        simp only [hsub, ↓reduceIte, hγ (Fin.last t), ihInit hpos hlt']
        ring

/-- **XOR basis multiplication table**: for all `i, j : Fin (2 ^ t)`,
`basis R γ i * basis R γ j = basisMulCoeff γ i j • basis R γ ⟨i ^^^ j, ...⟩`. -/
theorem basis_mul {t : ℕ} (γ : Fin t → R) (i j : Fin (2 ^ t)) :
    basis R γ i * basis R γ j =
      basisMulCoeff γ i j • basis R γ ⟨(i : ℕ) ^^^ (j : ℕ), Nat.xor_lt_two_pow i.isLt j.isLt⟩ := by
  induction t with
  | zero =>
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    have hj : j = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi hj
    rw [show (⟨0, by decide⟩ : Fin (2 ^ 0)) = 0 from Fin.ext (by omega), basis_zero_step,
      one_mul, basisMulCoeff, one_smul, basis_zero_step]
  | succ t ih =>
    have _h2 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
    dsimp only [basisMulCoeff]
    by_cases hi : (i : ℕ) < 2 ^ t <;> by_cases hj : (j : ℕ) < 2 ^ t
    · have hxor : ((i : ℕ) ^^^ (j : ℕ)) < 2 ^ t := Nat.xor_lt_two_pow hi hj
      simp only [hi, hj, ↓reduceIte]
      rw [basis_apply_lt γ hi, basis_apply_lt γ hj, basis_apply_lt γ hxor, ← map_mul,
        ih (Fin.init γ) ⟨i.val, hi⟩ ⟨j.val, hj⟩, inl_smul]
    · have hjge : 2 ^ t ≤ (j : ℕ) := Nat.le_of_not_lt hj
      have hj' : (j : ℕ) - 2 ^ t < 2 ^ t := by omega
      have hxor_eq : (i : ℕ) ^^^ (j : ℕ) = 2 ^ t + ((i : ℕ) ^^^ ((j : ℕ) - 2 ^ t)) := by
        calc
          (i : ℕ) ^^^ (j : ℕ) = (i : ℕ) ^^^ (2 ^ t + ((j : ℕ) - 2 ^ t)) := by
            rw [Nat.add_sub_of_le hjge]
          _ = 2 ^ t + ((i : ℕ) ^^^ ((j : ℕ) - 2 ^ t)) := xor_lt_two_pow_add hi hj'
      have hxorge : 2 ^ t ≤ (i : ℕ) ^^^ (j : ℕ) := by omega
      simp only [hi, hj, ↓reduceIte]
      rw [basis_apply_lt γ hi, basis_apply_ge γ hjge, inl_mul_inr,
        ih (Fin.init γ) ⟨j.val - 2 ^ t, hj'⟩ ⟨i.val, hi⟩, inr_smul, basis_apply_ge γ hxorge]
      exact congrArg (fun k ↦ basisMulCoeff (Fin.init γ) (j.val - 2 ^ t) i.val •
          inr R γ (basis R (Fin.init γ) k))
        (Fin.ext (by dsimp only; rw [hxor_eq, Nat.add_sub_cancel_left, Nat.xor_comm]))
    · have hige : 2 ^ t ≤ (i : ℕ) := Nat.le_of_not_lt hi
      have hi' : (i : ℕ) - 2 ^ t < 2 ^ t := by omega
      have hxor_eq : (i : ℕ) ^^^ (j : ℕ) = 2 ^ t + (((i : ℕ) - 2 ^ t) ^^^ (j : ℕ)) := by
        calc
          (i : ℕ) ^^^ (j : ℕ) = (2 ^ t + ((i : ℕ) - 2 ^ t)) ^^^ (j : ℕ) := by
            rw [Nat.add_sub_of_le hige]
          _ = 2 ^ t + (((i : ℕ) - 2 ^ t) ^^^ (j : ℕ)) := xor_two_pow_add_lt hi' hj
      have hxorge : 2 ^ t ≤ (i : ℕ) ^^^ (j : ℕ) := by omega
      simp only [hi, hj, ↓reduceIte]
      rw [basis_apply_ge γ hige, basis_apply_lt γ hj, inr_mul_inl,
        star_basis (Fin.init γ) ⟨j.val, hj⟩, basis_apply_ge γ hxorge]
      split_ifs with hj0
      · simp only [one_mul, ih (Fin.init γ) ⟨i.val - 2 ^ t, hi'⟩ ⟨j.val, hj⟩, inr_smul]
        exact congrArg (fun k ↦ basisMulCoeff (Fin.init γ) (i.val - 2 ^ t) j.val •
            inr R γ (basis R (Fin.init γ) k))
          (Fin.ext (by dsimp only; rw [hxor_eq, Nat.add_sub_cancel_left]))
      · simp only [mul_neg, neg_mul, ih (Fin.init γ) ⟨i.val - 2 ^ t, hi'⟩ ⟨j.val, hj⟩,
          map_neg, inr_smul, neg_smul, one_mul]
        exact congrArg (fun k ↦ -(basisMulCoeff (Fin.init γ) (i.val - 2 ^ t) j.val •
            inr R γ (basis R (Fin.init γ) k)))
          (Fin.ext (by dsimp only; rw [hxor_eq, Nat.add_sub_cancel_left]))
    · have hige : 2 ^ t ≤ (i : ℕ) := Nat.le_of_not_lt hi
      have hjge : 2 ^ t ≤ (j : ℕ) := Nat.le_of_not_lt hj
      have hi' : (i : ℕ) - 2 ^ t < 2 ^ t := by omega
      have hj' : (j : ℕ) - 2 ^ t < 2 ^ t := by omega
      have hxor_eq : (i : ℕ) ^^^ (j : ℕ) = ((i : ℕ) - 2 ^ t) ^^^ ((j : ℕ) - 2 ^ t) := by
        calc
          (i : ℕ) ^^^ (j : ℕ) = (2 ^ t + ((i : ℕ) - 2 ^ t)) ^^^ (2 ^ t + ((j : ℕ) - 2 ^ t)) := by
            rw [Nat.add_sub_of_le hige, Nat.add_sub_of_le hjge]
          _ = ((i : ℕ) - 2 ^ t) ^^^ ((j : ℕ) - 2 ^ t) := xor_two_pow_add_two_pow_add hi' hj'
      have hxorlt : ((i : ℕ) ^^^ (j : ℕ)) < 2 ^ t := by
        rw [hxor_eq]; exact Nat.xor_lt_two_pow hi' hj'
      simp only [hi, hj, ↓reduceIte]
      rw [basis_apply_ge γ hige, basis_apply_ge γ hjge, inr_mul_inr,
        star_basis (Fin.init γ) ⟨j.val - 2 ^ t, hj'⟩, basis_apply_lt γ hxorlt]
      split_ifs with hj0
      · simp only [mul_one, ih (Fin.init γ) ⟨j.val - 2 ^ t, hj'⟩ ⟨i.val - 2 ^ t, hi'⟩,
          inl_smul, smul_smul]
        exact congrArg (fun k ↦ (γ (Fin.last t) *
              basisMulCoeff (Fin.init γ) (j.val - 2 ^ t) (i.val - 2 ^ t)) •
            inl R γ (basis R (Fin.init γ) k))
          (Fin.ext (by dsimp only; rw [Nat.xor_comm, hxor_eq]))
      · simp only [mul_neg, neg_mul, ih (Fin.init γ) ⟨j.val - 2 ^ t, hj'⟩ ⟨i.val - 2 ^ t, hi'⟩,
          map_neg, inl_smul, smul_neg, neg_smul, mul_one, smul_smul]
        exact congrArg (fun k ↦ -((γ (Fin.last t) *
              basisMulCoeff (Fin.init γ) (j.val - 2 ^ t) (i.val - 2 ^ t)) •
            inl R γ (basis R (Fin.init γ) k)))
          (Fin.ext (by dsimp only; rw [Nat.xor_comm, hxor_eq]))

/-- **Basis-square formula**: `basis R γ i * basis R γ i = basisMulCoeff γ i i • 1`. -/
theorem basis_sq {t : ℕ} (γ : Fin t → R) (i : Fin (2 ^ t)) :
    basis R γ i * basis R γ i = basisMulCoeff γ i i • (1 : Tower R t γ) := by
  have h := basis_mul γ i i
  rw [show (⟨(i : ℕ) ^^^ (i : ℕ), Nat.xor_lt_two_pow i.isLt i.isLt⟩ : Fin (2 ^ t)) = 0 from
    Fin.ext (by simp [Nat.xor_self]), basis_zero] at h
  exact h

/-- **Basis anticommutativity**: distinct imaginary basis vectors `e_i` and `e_j` (`0 < i, j`,
`i ≠ j`) anticommute over every commutative ring `R`. -/
theorem basis_mul_anticomm {t : ℕ} (γ : Fin t → R) {i j : Fin (2 ^ t)}
    (hi : 0 < (i : ℕ)) (hj : 0 < (j : ℕ)) (hij : i ≠ j) :
    basis R γ i * basis R γ j = -(basis R γ j * basis R γ i) := by
  have hxor_ne : (j : ℕ) ^^^ (i : ℕ) ≠ 0 := by
    intro h0
    exact hij.symm (Fin.ext (eq_of_xor_eq_zero h0))
  have hstar1 : star (basis R γ j * basis R γ i) = basis R γ i * basis R γ j := by
    rw [star_mul, star_basis_of_pos γ hi, star_basis_of_pos γ hj, neg_mul_neg]
  have hstar2 : star (basis R γ j * basis R γ i) = -(basis R γ j * basis R γ i) := by
    rw [basis_mul γ j i, StructurableAlgebra.star_smul,
      star_basis_of_pos γ (Nat.pos_of_ne_zero hxor_ne), smul_neg]
  exact hstar1.symm.trans hstar2

end XORMultiplication

/-! ### 3. Diagonal norm formula and division criterion -/

section DiagonalNormAndDivision

variable {R : Type*} [CommRing R]

/-- Diagonal norm weight `η_i` in the norm expansion `cdNorm x = ∑ i, η_i * x_i ^ 2` for
`Tower R t γ`: `η_0 = 1` and `η_{2^t + j} = -γ_t * η_j`. -/
@[expose] def basisNormWeight : ∀ {t : ℕ}, (Fin t → R) → ℕ → R
  | 0, _, _ => 1
  | t + 1, γ, i =>
    if i < 2 ^ t then basisNormWeight (Fin.init γ) i
    else -(γ (Fin.last t)) * basisNormWeight (Fin.init γ) (i - 2 ^ t)

/-- When `γ_k = -1` for every `k`, all diagonal norm weights `η_i` equal `1`. -/
theorem basisNormWeight_neg_one {t : ℕ} {γ : Fin t → R} (hγ : ∀ k : Fin t, γ k = -1)
    (i : ℕ) : basisNormWeight γ i = 1 := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    dsimp only [basisNormWeight]
    split_ifs with hlt
    · exact ih (fun k ↦ hγ k.castSucc) i
    · rw [hγ (Fin.last t), ih (γ := Fin.init γ) (fun k ↦ hγ k.castSucc) (i - 2 ^ t)]
      ring

private lemma fst_sum {t : ℕ} (γ : Fin (t + 1) → R) {ι : Type*} (s : Finset ι)
    (f : ι → Tower R (t + 1) γ) : (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  let fstHom : Tower R (t + 1) γ →+ Tower R t (Fin.init γ) :=
    { toFun := fst, map_zero' := fst_zero, map_add' := fst_add }
  exact map_sum fstHom f s

private lemma snd_sum {t : ℕ} (γ : Fin (t + 1) → R) {ι : Type*} (s : Finset ι)
    (f : ι → Tower R (t + 1) γ) : (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  let sndHom : Tower R (t + 1) γ →+ Tower R t (Fin.init γ) :=
    { toFun := snd, map_zero' := snd_zero, map_add' := snd_add }
  exact map_sum sndHom f s

private lemma basis_repr_split {t : ℕ} (γ : Fin (t + 1) → R) (x : Tower R (t + 1) γ) :
    x.fst = ∑ j : Fin (2 ^ t),
        ((basis R γ).repr x ⟨j.val, lt_trans j.isLt
          (Nat.pow_lt_pow_right (by decide) (by omega))⟩) • basis R (Fin.init γ) j ∧
      x.snd = ∑ j : Fin (2 ^ t),
        ((basis R γ).repr x ⟨2 ^ t + j.val, by rw [pow_succ']; omega⟩) •
          basis R (Fin.init γ) j := by
  have hx : x = ∑ i : Fin (2 ^ (t + 1)), (basis R γ).repr x i • basis R γ i :=
    ((basis R γ).sum_repr x).symm
  have hsum := Fintype.sum_equiv (succIdxEquiv t)
    (fun s ↦ (basis R γ).repr x (succIdxEquiv t s) • basis R γ (succIdxEquiv t s))
    (fun i ↦ (basis R γ).repr x i • basis R γ i) (fun _ ↦ rfl)
  rw [← hsum, Fintype.sum_sum_type] at hx
  have h2 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
  have hleft :
      ∑ j : Fin (2 ^ t), (basis R γ).repr x (succIdxEquiv t (Sum.inl j)) •
          basis R γ (succIdxEquiv t (Sum.inl j)) =
        inl R γ (∑ j : Fin (2 ^ t),
          ((basis R γ).repr x ⟨j.val, lt_trans j.isLt
            (Nat.pow_lt_pow_right (by decide) (by omega))⟩) • basis R (Fin.init γ) j) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (succIdxEquiv t (Sum.inl j) : ℕ) < 2 ^ t := by simp [succIdxEquiv]
    rw [basis_apply_lt γ hj, ← inl_smul]
    exact congrArg (inl R γ) (congrArg₂ (· • basis R (Fin.init γ) ·)
      (congrArg ((basis R γ).repr x) (Fin.ext (by simp [succIdxEquiv])))
      (Fin.ext (by simp [succIdxEquiv])))
  have hright :
      ∑ j : Fin (2 ^ t), (basis R γ).repr x (succIdxEquiv t (Sum.inr j)) •
          basis R γ (succIdxEquiv t (Sum.inr j)) =
        inr R γ (∑ j : Fin (2 ^ t),
          ((basis R γ).repr x ⟨2 ^ t + j.val, by omega⟩) • basis R (Fin.init γ) j) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : 2 ^ t ≤ (succIdxEquiv t (Sum.inr j) : ℕ) := by simp [succIdxEquiv]
    rw [basis_apply_ge γ hj, ← inr_smul]
    exact congrArg (inr R γ) (congrArg₂ (· • basis R (Fin.init γ) ·)
      (congrArg ((basis R γ).repr x) (Fin.ext (by simp [succIdxEquiv]; omega)))
      (Fin.ext (by simp [succIdxEquiv])))
  rw [hleft, hright] at hx
  refine ⟨?_, ?_⟩
  · have hf := congrArg fst hx
    simpa [fst_add, fst_sum] using hf
  · have hs := congrArg snd hx
    simpa [snd_add, snd_sum] using hs

private lemma basis_repr_sum {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    [Module R M] (b : Module.Basis ι R M) (c : ι → R) (j : ι) :
    b.repr (∑ i : ι, c i • b i) j = c j := by
  classical
  simp [Finsupp.single_apply]

private lemma basis_repr_fst {t : ℕ} (γ : Fin (t + 1) → R) (x : Tower R (t + 1) γ)
    (j : Fin (2 ^ t)) :
    (basis R (Fin.init γ)).repr x.fst j =
      (basis R γ).repr x ⟨j.val, lt_trans j.isLt
        (Nat.pow_lt_pow_right (by decide) (by omega))⟩ := by
  rw [(basis_repr_split γ x).1, basis_repr_sum]

private lemma basis_repr_snd {t : ℕ} (γ : Fin (t + 1) → R) (x : Tower R (t + 1) γ)
    (j : Fin (2 ^ t)) :
    (basis R (Fin.init γ)).repr x.snd j =
      (basis R γ).repr x ⟨2 ^ t + j.val, by rw [pow_succ']; omega⟩ := by
  rw [(basis_repr_split γ x).2, basis_repr_sum]

/-- **Diagonal norm formula**: for every `x : Tower R t γ`,
`cdNorm x = ∑ i : Fin (2 ^ t), basisNormWeight γ i * ((basis R γ).repr x i) ^ 2`. -/
theorem cdNorm_eq_sum_basisNormWeight {t : ℕ} (γ : Fin t → R) (x : Tower R t γ) :
    cdNorm x = ∑ i : Fin (2 ^ t), basisNormWeight γ i * ((basis R γ).repr x i) ^ 2 := by
  induction t with
  | zero =>
    have h0 : (basis R γ).repr x 0 = zeroEquivBase R γ x := by
      have hx : x = (basis R γ).repr x 0 • basis R γ 0 := by
        have h := ((basis R γ).sum_repr x).symm
        rwa [Finset.sum_eq_single (0 : Fin (2 ^ 0))
          (fun b _ hne ↦ absurd (Fin.ext (by omega)) hne)
          (fun hmem ↦ absurd (Finset.mem_univ _) hmem)] at h
      have hx' := congrArg (zeroEquivBase R γ) hx
      rw [basis_zero, zeroEquivBase_map_smul, map_one, mul_one] at hx'
      exact hx'.symm
    rw [Finset.sum_eq_single (0 : Fin (2 ^ 0))
      (fun b _ hne ↦ absurd (Fin.ext (by omega)) hne)
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
    rw [cdNorm_zero_step, ← h0, basisNormWeight, one_mul, sq]
  | succ t ih =>
    have _h2 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
    rw [cdNorm_succ_step, ih (Fin.init γ) x.fst, ih (Fin.init γ) x.snd]
    have hsum := (Fintype.sum_equiv (succIdxEquiv t)
      (fun s ↦ basisNormWeight γ (succIdxEquiv t s) * ((basis R γ).repr x (succIdxEquiv t s)) ^ 2)
      (fun i ↦ basisNormWeight γ i * ((basis R γ).repr x i) ^ 2)
      (fun _ ↦ rfl)).symm
    rw [hsum, Fintype.sum_sum_type, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have he : (succIdxEquiv t (Sum.inl j) : ℕ) = j.val := by simp [succIdxEquiv]
      have hfi : succIdxEquiv t (Sum.inl j) =
          ⟨j.val, lt_trans j.isLt (Nat.pow_lt_pow_right (by decide) (by omega))⟩ :=
        Fin.ext he
      rw [he, basisNormWeight, hfi, basis_repr_fst]
      simp only [j.isLt, ↓reduceIte]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have he : (succIdxEquiv t (Sum.inr j) : ℕ) = 2 ^ t + j.val := by
        simp [succIdxEquiv]; omega
      have hnlt : ¬ (2 ^ t + j.val < 2 ^ t) := by omega
      have hfi : succIdxEquiv t (Sum.inr j) = ⟨2 ^ t + j.val, by omega⟩ := Fin.ext he
      rw [he, basisNormWeight, hfi, basis_repr_snd]
      simp only [hnlt, ↓reduceIte, Nat.add_sub_cancel_left]
      ring

/-- Diagonal norm of a basis vector `e_i` equals `basisNormWeight γ i`. -/
@[simp, grind =] theorem cdNorm_basis {t : ℕ} (γ : Fin t → R) (i : Fin (2 ^ t)) :
    cdNorm (basis R γ i) = basisNormWeight γ i := by
  rw [cdNorm_eq_sum_basisNormWeight, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- When all parameters satisfy `γ_k = -1`, the norm of `x` is the sum of squares of its basis
coordinates. -/
theorem cdNorm_eq_sum_sq_of_neg_one {t : ℕ} {γ : Fin t → R} (hγ : ∀ k : Fin t, γ k = -1)
    (x : Tower R t γ) :
    cdNorm x = ∑ i : Fin (2 ^ t), ((basis R γ).repr x i) ^ 2 := by
  rw [cdNorm_eq_sum_basisNormWeight]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [basisNormWeight_neg_one hγ, one_mul]

/-- **Schafer's finite-dimensional division characterization**: over any field `K`, `Tower K t γ`
is a nonassociative division ring if and only if it has no nonzero zero divisors. -/
theorem isDivisionRing_iff_noZeroDivisors (K : Type*) [Field K] (t : ℕ) (γ : Fin t → K) :
    NonAssocRing.IsDivisionRing (Tower K t γ) ↔ NoZeroDivisors (Tower K t γ) :=
  NonAssocRing.isDivisionRing_iff_noZeroDivisors (F := K) (A := Tower K t γ)

end DiagonalNormAndDivision

end CayleyDickson.Tower

end -- public section

end PaperLib
