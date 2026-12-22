module

public import PaperLib.Combinatorics.SymmetricFunction.Omega
public import PaperLib.RepresentationTheory.Symmetric.LittlewoodRichardson

import PaperLib.Combinatorics.SymmetricFunction.SkewJacobiTrudi
import PaperLib.Combinatorics.SymmetricFunction.StablePieri

/-!
# Stable Skew Jacobi–Trudi, Littlewood–Richardson Calculus, and Kostka Triangularity

This module develops three interconnected pillars across `TauCeti.SymmetricFunction`, together
with concrete non-degenerate basis-expansion and multiplicity witnesses:

1. **Stable skew Jacobi–Trudi and Nägelsbach–Kostka identities** (`namespace SymmetricFunction`):
   skew determinantal formulas over `TauCeti.SymmetricFunction.hsymmInt` and
   `TauCeti.SymmetricFunction.esymmInt`.
2. **Stable Littlewood–Richardson calculus** (`namespace SymmetricFunction`): Schur products,
   Hall characterization, symmetry, conjugation, vanishing, Pieri rules, and skew Hall
   adjointness.
3. **Kostka unitriangularity and integral inverse Kostka** (`namespace SymmetricFunction`):
   dominance triangularity of `h_μ` in `(s_ν)` and `s_μ` in `(m_ν)`, and integral `K⁻¹`.
4. **Concrete non-degenerate witnesses**: `c^{(3,2,1)}_{(2,1),(2,1)} = 2`,
   `c^{(2,2)}_{(2),(2)} = 1`, `K_{(2,1),(1,1,1)} = 2`, a `3 × 3` Jacobi–Trudi determinant
   witness, and the expansions of `s_{(2,1)}` in the `h`, `m`, `e`, and `p` bases:
   `s_{(2,1)} = h_{(2,1)} - h_{(3)} = m_{(2,1)} + 2 m_{(1,1,1)} = e_{(2,1)} - e_{(3)}` and
   `3 s_{(2,1)} = p_{(1,1,1)} - p_{(3)}`.

## Main declarations

- `SymmetricFunction.of_stableSkewSchur_eq_det_hsymmInt`,
  `SymmetricFunction.of_stableSkewSchur_eq_det_esymmInt`
- `SymmetricFunction.of_stableSchur_mul_of_stableSchur`,
  `SymmetricFunction.littlewoodRichardsonCoeff_eq_hallInner`,
  `SymmetricFunction.littlewoodRichardsonCoeff_comm`,
  `SymmetricFunction.littlewoodRichardsonCoeff_conjugate`,
  `SymmetricFunction.of_stableSkewSchur_eq_sum_littlewoodRichardsonCoeff`,
  `SymmetricFunction.hallInner_of_stableSkewSchur_left_mul`
- `SymmetricFunction.stableHsymmPart_eq_stableSchur_add_sum_strictlyDominates`,
  `SymmetricFunction.stableSchur_eq_stableMsymm_add_sum_strictlyDominates`,
  `SymmetricFunction.exists_inverseKostka_stableSchur_eq_sum_stableHsymmPart`,
  `SymmetricFunction.stableSchur_eq_stableHsymmPart_add_sum_strictlyDominates`
- `SymmetricFunction.littlewoodRichardsonCoeff_twoOne_twoOne_threeTwoOne`,
  `SymmetricFunction.kostkaNumber_singletonSecondRow_one_ones_three`,
  `SymmetricFunction.stableSchur_singletonSecondRow_one`,
  `SymmetricFunction.stableSchur_singletonSecondRow_one_eq_msymm`,
  `SymmetricFunction.stableSchur_singletonSecondRow_one_eq_esymm`,
  `SymmetricFunction.three_smul_stableSchur_singletonSecondRow_one_eq_psum`

## References

* Dang Tuan Hiep, Khai-Hoan Nguyen-Dang, *Supersymmetric Schur polynomials have saturated Newton
  polytopes*, arXiv:2507.22528 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SymmetricFunction

open TauCeti (stableSymmetricSubmodule stableSymmetricMul stableSchur stableSchurBasis
  stableSkewSchur stableHsymm stableEsymm stableHsymmBasis stableHsymmPart stableMsymm
  stableMsymmBasis stableOmega stableHallInner littlewoodRichardsonCoeff
  littlewoodRichardsonCoeff_def kostkaNumber kostkaNumber_def kostkaNumber_self
  dominates_of_kostkaNumber_ne_zero
  kostkaNumber_eq_zero_of_not_dominates diagramKostkaNumber LRTableau
  schurPoly skewSchurPoly shapePartition ofPartition_shapePartition
  coe_stableSymmetricProj_stableSchur coe_stableSymmetricProj_stableHsymm
  coe_stableSymmetricProj_stableEsymm coe_stableSymmetricProj_stableSymmetricMul
  coe_stableSymmetricProj_stableSkewSchur coe_stableSymmetricProj_stableHsymmPart
  coe_stableSymmetricProj_stableMsymm stableSchurBasis_apply stableHsymmBasis_apply
  stableHsymmPart_eq_sum_kostkaNumber_smul_stableSchur
  stableSchur_eq_sum_kostkaNumber_smul_stableMsymm
  stableSchurBasis_repr_stableSchur_mul_stableHsymm
  stableSchurBasis_repr_stableSchur_mul_stableEsymm isEmpty_lrTableau_of_not_le)

/-! ### 1. Public Stable Skew Jacobi–Trudi and Nägelsbach–Kostka Identities -/

section StableJacobiTrudi
section StableDeterminants
variable {R : Type*} [CommRing R]

/-- **Stable skew Jacobi–Trudi identity**: for any commutative ring `R`, Young diagrams `inner`
and `outer`, and `r` bounding both `inner.colLen 0` and `outer.colLen 0`,
$s_{\mathrm{outer}/\mathrm{inner}} = \det(h_{\mathrm{outer}_i - i - (\mathrm{inner}_j - j)})$
in $\Lambda_R$ (with both sides zero if `¬ inner ≤ outer`). -/
theorem of_stableSkewSchur_eq_det_hsymmInt (inner outer : YoungDiagram) {r : ℕ}
    (hinner : inner.colLen 0 ≤ r) (houter : outer.colLen 0 ≤ r) :
    (DirectSum.of _ (outer.card - inner.card)
        (stableSkewSchur R inner outer) : TauCeti.SymmetricFunction R) =
      (Matrix.of fun i j : Fin r ↦ TauCeti.SymmetricFunction.hsymmInt R
        ((outer.rowLen i : ℤ) - (i : ℕ) - ((inner.rowLen j : ℤ) - (j : ℕ)))).det :=
  TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
    rw [TauCeti.SymmetricFunction.specialization_of, coe_stableSymmetricProj_stableSkewSchur,
      TauCeti.skewSchurPoly_eq_det_hsymmInt d R inner outer hinner houter, AlgHom.map_det]
    congr 1; ext i j : 1; simp [TauCeti.SymmetricFunction.specialization_hsymmInt]

/-- **Stable skew Nägelsbach–Kostka (dual skew Jacobi–Trudi) identity**: for any commutative ring
`R`, Young diagrams `inner` and `outer`, and `r` bounding both `inner.rowLen 0` and
`outer.rowLen 0`,
$s_{\mathrm{outer}/\mathrm{inner}} = \det(e_{\mathrm{outer}'_i - i - (\mathrm{inner}'_j - j)})$
in $\Lambda_R$. -/
theorem of_stableSkewSchur_eq_det_esymmInt (inner outer : YoungDiagram) {r : ℕ}
    (hinner : inner.rowLen 0 ≤ r) (houter : outer.rowLen 0 ≤ r) :
    (DirectSum.of _ (outer.card - inner.card)
        (stableSkewSchur R inner outer) : TauCeti.SymmetricFunction R) =
      (Matrix.of fun i j : Fin r ↦ TauCeti.SymmetricFunction.esymmInt R
        ((outer.colLen i : ℤ) - (i : ℕ) - ((inner.colLen j : ℤ) - (j : ℕ)))).det := by
  have hdet := congrArg (TauCeti.SymmetricFunction.omega R)
    (of_stableSkewSchur_eq_det_hsymmInt (R := R) inner.transpose outer.transpose
      (by simpa [YoungDiagram.colLen_transpose] using hinner)
      (by simpa [YoungDiagram.colLen_transpose] using houter))
  rw [TauCeti.SymmetricFunction.omega_of_stableSkewSchur, YoungDiagram.transpose_transpose,
    YoungDiagram.transpose_transpose, ← AlgEquiv.coe_toAlgHom, AlgHom.map_det] at hdet
  refine hdet.trans ?_
  congr 1; ext i j : 1
  simp [YoungDiagram.rowLen_transpose, TauCeti.SymmetricFunction.omega_hsymmInt]
end StableDeterminants
end StableJacobiTrudi

/-! ### 2. Stable Littlewood–Richardson Rule, Symmetry, Conjugation, and Hall Adjointness -/

section StableLittlewoodRichardson
private theorem of_stableSchur_equivCast (R : Type*) [CommSemiring R] :
    ∀ (m l : ℕ) (h : m = l) (p : m.Partition),
      (DirectSum.of _ l (stableSchur R (Equiv.cast (congrArg Nat.Partition h) p)) :
        TauCeti.SymmetricFunction R) = DirectSum.of _ m (stableSchur R p) := by
  rintro _ _ rfl _; rfl

private theorem ofPartition_equivCast : ∀ (m l : ℕ) (h : m = l) (p : m.Partition),
    YoungDiagram.ofPartition (Equiv.cast (congrArg Nat.Partition h) p) =
      YoungDiagram.ofPartition p := by rintro _ _ rfl _; rfl

private theorem of_stableSchur_shapePartition_eq_toPartition (R : Type*) [CommSemiring R]
    (outer : YoungDiagram) {k : ℕ} (hk : k = outer.card) :
    (DirectSum.of _ outer.card (stableSchur R (shapePartition outer)) :
        TauCeti.SymmetricFunction R) =
      DirectSum.of _ k (stableSchur R (outer.toPartition hk.symm)) :=
  TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
    simp [coe_stableSymmetricProj_stableSchur, TauCeti.schurPoly_eq_rename,
      ofPartition_shapePartition, YoungDiagram.ofPartition_toPartition]

/-- **Stable Littlewood–Richardson rule in $\Lambda_R$**: for every commutative semiring `R`,
$s_\lambda \cdot s_\mu = \sum_{\nu \vdash a+b} c^\nu_{\lambda\mu}\, s_\nu$. -/
theorem of_stableSchur_mul_of_stableSchur {R : Type*} [CommSemiring R] {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) :
    (DirectSum.of _ a (stableSchur R lam) : TauCeti.SymmetricFunction R) *
        DirectSum.of _ b (stableSchur R mu) =
      ∑ nu : (a + b).Partition,
        (littlewoodRichardsonCoeff lam mu nu : R) • DirectSum.of _ (a + b) (stableSchur R nu) :=
  TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
    simp only [map_mul, map_sum, TauCeti.SymmetricFunction.specialization_of,
      coe_stableSymmetricProj_stableSchur, Nat.cast_smul_eq_nsmul,
      TauCeti.schurPoly_mul_schurPoly_eq_sum_littlewoodRichardsonCoeff]
    exact Finset.sum_congr rfl fun nu _ ↦ by
      rw [map_nsmul, TauCeti.SymmetricFunction.specialization_of,
        coe_stableSymmetricProj_stableSchur]

/-- **Homogeneous Littlewood–Richardson rule** in `TauCeti.stableSymmetricSubmodule R (a + b)`. -/
theorem stableSymmetricMul_stableSchur_stableSchur {R : Type*} [CommSemiring R] {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) :
    stableSymmetricMul R a b (stableSchur R lam) (stableSchur R mu) =
      ∑ nu : (a + b).Partition, (littlewoodRichardsonCoeff lam mu nu : R) • stableSchur R nu :=
  TauCeti.stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
    simp only [coe_stableSymmetricProj_stableSymmetricMul, coe_stableSymmetricProj_stableSchur,
      map_sum, Submodule.coe_sum, Nat.cast_smul_eq_nsmul,
      TauCeti.schurPoly_mul_schurPoly_eq_sum_littlewoodRichardsonCoeff]
    exact Finset.sum_congr rfl fun nu _ ↦ by
      rw [map_nsmul, AddSubmonoidClass.coe_nsmul, coe_stableSymmetricProj_stableSchur]

/-- Schur-basis coordinate of `stableSymmetricMul R a b (stableSchur R lam) (stableSchur R mu)`
at `nu` equals `c^nu_{lam, mu}`. -/
theorem stableSchurBasis_repr_stableSymmetricMul {R : Type*} [CommRing R]
    {a b : ℕ} (lam : a.Partition) (mu : b.Partition) (nu : (a + b).Partition) :
    (stableSchurBasis R (a + b)).repr
        (stableSymmetricMul R a b (stableSchur R lam) (stableSchur R mu)) nu =
      (littlewoodRichardsonCoeff lam mu nu : R) := by
  rw [stableSymmetricMul_stableSchur_stableSchur, map_sum, sum_apply]
  simp [← stableSchurBasis_apply, Finsupp.single_apply]

/-- **Hall inner-product characterization of Littlewood–Richardson coefficients**:
$c^\nu_{\lambda\mu} = \langle s_\lambda s_\mu, s_\nu \rangle$ over any commutative ring `R`. -/
theorem littlewoodRichardsonCoeff_eq_hallInner {R : Type*} [CommRing R] {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) (nu : (a + b).Partition) :
    (littlewoodRichardsonCoeff lam mu nu : R) = TauCeti.SymmetricFunction.hallInner R
      ((DirectSum.of _ a (stableSchur R lam) : TauCeti.SymmetricFunction R) *
        DirectSum.of _ b (stableSchur R mu)) (DirectSum.of _ (a + b) (stableSchur R nu)) := by
  rw [DirectSum.of_mul_of, TauCeti.gMul_mul_stableSymmetricSubmodule (stableSchur R lam) _,
    TauCeti.SymmetricFunction.hallInner_of_of, TauCeti.stableHallInner_stableSchur_right,
    stableSchurBasis_repr_stableSymmetricMul]

/-- **Symmetry of Littlewood–Richardson coefficients**: $c^\nu_{\lambda\mu} = c^\nu_{\mu\lambda}$
up to casting $\nu \vdash a + b$ along `add_comm a b`. -/
theorem littlewoodRichardsonCoeff_comm {a b : ℕ} (lam : a.Partition) (mu : b.Partition)
    (nu : (a + b).Partition) : littlewoodRichardsonCoeff lam mu nu =
      littlewoodRichardsonCoeff mu lam (Equiv.cast (congrArg Nat.Partition (add_comm a b)) nu) :=
  Nat.cast_injective (R := ℤ) <| by
    rw [littlewoodRichardsonCoeff_eq_hallInner (R := ℤ) lam mu nu,
      littlewoodRichardsonCoeff_eq_hallInner (R := ℤ) mu lam _, mul_comm,
      of_stableSchur_equivCast ℤ (a + b) (b + a) (add_comm a b) nu]

/-- **Conjugation invariance of Littlewood–Richardson coefficients**:
$c^{\nu'}_{\lambda'\mu'} = c^\nu_{\lambda\mu}$. -/
theorem littlewoodRichardsonCoeff_conjugate {a b : ℕ} (lam : a.Partition) (mu : b.Partition)
    (nu : (a + b).Partition) :
    littlewoodRichardsonCoeff lam.conjugate mu.conjugate nu.conjugate =
      littlewoodRichardsonCoeff lam mu nu := Nat.cast_injective (R := ℤ) <| by
  rw [littlewoodRichardsonCoeff_eq_hallInner (R := ℤ) lam.conjugate mu.conjugate nu.conjugate,
    littlewoodRichardsonCoeff_eq_hallInner (R := ℤ) lam mu nu,
    ← TauCeti.SymmetricFunction.omega_of_stableSchur lam,
    ← TauCeti.SymmetricFunction.omega_of_stableSchur mu,
    ← TauCeti.SymmetricFunction.omega_of_stableSchur nu, ← map_mul,
    TauCeti.SymmetricFunction.hallInner_omega_omega]

/-- Left containment vanishing: if $D(\lambda) \not\subseteq D(\nu)$, then
$c^\nu_{\lambda\mu} = 0$. -/
theorem littlewoodRichardsonCoeff_eq_zero_of_not_le_left {a b : ℕ} (lam : a.Partition)
    (mu : b.Partition) (nu : (a + b).Partition)
    (h : ¬ YoungDiagram.ofPartition lam ≤ YoungDiagram.ofPartition nu) :
    littlewoodRichardsonCoeff lam mu nu = 0 := by
  rw [littlewoodRichardsonCoeff_def]
  have := isEmpty_lrTableau_of_not_le (μ := YoungDiagram.ofPartition mu) h
  exact Nat.card_of_isEmpty

/-- Right containment vanishing: if $D(\mu) \not\subseteq D(\nu)$, then
$c^\nu_{\lambda\mu} = 0$. -/
theorem littlewoodRichardsonCoeff_eq_zero_of_not_le_right {a b : ℕ} (lam : a.Partition)
    (mu : b.Partition) (nu : (a + b).Partition)
    (h : ¬ YoungDiagram.ofPartition mu ≤ YoungDiagram.ofPartition nu) :
    littlewoodRichardsonCoeff lam mu nu = 0 := by
  rw [littlewoodRichardsonCoeff_comm]
  refine littlewoodRichardsonCoeff_eq_zero_of_not_le_left _ _ _
    (by rwa [ofPartition_equivCast (a + b) (b + a) (add_comm a b) nu])

/-- **Pieri specialization of Littlewood–Richardson coefficients**:
$c^\nu_{\lambda,(b)} = 1$ if $D(\nu)/D(\lambda)$ is a horizontal strip, and $0$ otherwise. -/
theorem littlewoodRichardsonCoeff_indiscrete {a : ℕ} (lam : a.Partition) (b : ℕ)
    (nu : (a + b).Partition) :
    littlewoodRichardsonCoeff lam (Nat.Partition.indiscrete b) nu =
      if (YoungDiagram.ofPartition nu).InterlacedBy (YoungDiagram.ofPartition lam)
      then 1 else 0 := Nat.cast_injective (R := ℤ) <| by
  have h1 := stableSchurBasis_repr_stableSymmetricMul (R := ℤ) lam (Nat.Partition.indiscrete b) nu
  have hsch : stableSchur ℤ (Nat.Partition.indiscrete b) = stableHsymm ℤ b :=
    TauCeti.stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp)
  rw [hsch, stableSchurBasis_repr_stableSchur_mul_stableHsymm] at h1
  rw [← h1]; split_ifs <;> simp

/-- **Dual Pieri specialization of Littlewood–Richardson coefficients**:
$c^\nu_{\lambda,(1^b)} = 1$ if $D(\nu)/D(\lambda)$ is a vertical strip, and $0$ otherwise. -/
theorem littlewoodRichardsonCoeff_ones {a : ℕ} (lam : a.Partition) (b : ℕ)
    (nu : (a + b).Partition) :
    littlewoodRichardsonCoeff lam (TauCeti.Nat.Partition.ones b) nu =
      if (YoungDiagram.ofPartition nu).IsVerticalStrip (YoungDiagram.ofPartition lam) then 1
      else 0 := Nat.cast_injective (R := ℤ) <| by
  have h1 :=
    stableSchurBasis_repr_stableSymmetricMul (R := ℤ) lam (TauCeti.Nat.Partition.ones b) nu
  have hsch : stableSchur ℤ (TauCeti.Nat.Partition.ones b) = stableEsymm ℤ b :=
    TauCeti.stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp)
  rw [hsch, stableSchurBasis_repr_stableSchur_mul_stableEsymm] at h1
  rw [← h1]; split_ifs <;> simp

/-- **Skew Schur Littlewood–Richardson expansion in $\Lambda_R$** for nested Young diagrams
`inner ≤ outer`: $s_{\mathrm{outer}/\mathrm{inner}} = \sum_\nu
c^{\mathrm{outer}}_{\mathrm{inner},\nu} s_\nu$. -/
theorem of_stableSkewSchur_eq_sum_littlewoodRichardsonCoeff {R : Type*} [CommSemiring R]
    {inner outer : YoungDiagram} (h : inner ≤ outer) :
    (DirectSum.of _ (outer.card - inner.card)
        (stableSkewSchur R inner outer) : TauCeti.SymmetricFunction R) =
      ∑ nu : (outer.card - inner.card).Partition,
        (littlewoodRichardsonCoeff (shapePartition inner) nu
          (outer.toPartition (Nat.add_sub_of_le
            (Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr h))).symm) : R) •
          DirectSum.of _ (outer.card - inner.card) (stableSchur R nu) := by
  rw [TauCeti.SymmetricFunction.of_stableSkewSchur_eq_sum_natCard_lrTableau_smul h]
  exact Finset.sum_congr rfl fun nu _ ↦ by
    rw [littlewoodRichardsonCoeff_def, ofPartition_shapePartition,
      YoungDiagram.ofPartition_toPartition]

/-- **Unconditional graded Hall adjointness of skewing** on `TauCeti.SymmetricFunction R` for all
Young diagrams `inner` and `outer` (including `¬ inner ≤ outer`, where both sides vanish):
$\langle s_{\mathrm{outer}/\mathrm{inner}}, y \rangle = \langle s_{\mathrm{outer}},
s_{\mathrm{inner}} \cdot y \rangle$. -/
theorem hallInner_of_stableSkewSchur_left_mul {R : Type*} [CommRing R]
    (inner outer : YoungDiagram) (y : TauCeti.SymmetricFunction R) :
    TauCeti.SymmetricFunction.hallInner R
        (DirectSum.of _ (outer.card - inner.card) (stableSkewSchur R inner outer)) y =
      TauCeti.SymmetricFunction.hallInner R
        (DirectSum.of _ outer.card (stableSchur R (shapePartition outer)))
        ((DirectSum.of _ inner.card (stableSchur R (shapePartition inner)) :
          TauCeti.SymmetricFunction R) * y) := by
  by_cases h : inner ≤ outer
  · exact TauCeti.SymmetricFunction.hallInner_of_stableSkewSchur_left h y
  · rw [TauCeti.SymmetricFunction.of_stableSkewSchur_eq_zero_of_not_le h, map_zero,
      LinearMap.zero_apply]; symm
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => rw [mul_add, map_add, hy₁, hy₂, add_zero]
    | of m g =>
      rw [DirectSum.of_mul_of,
        TauCeti.gMul_mul_stableSymmetricSubmodule (stableSchur R (shapePartition inner)) g]
      by_cases hdeg : inner.card + m = outer.card
      · rw [of_stableSchur_shapePartition_eq_toPartition R outer hdeg,
          TauCeti.SymmetricFunction.hallInner_of_of, TauCeti.stableHallInner_comm,
          ← (stableSchurBasis R m).sum_repr g]; simp only [map_sum, LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun mu _ ↦ ?_
        rw [map_smul, map_smul, LinearMap.smul_apply, stableSchurBasis_apply,
          TauCeti.stableHallInner_stableSchur_right, stableSchurBasis_repr_stableSymmetricMul,
          littlewoodRichardsonCoeff_eq_zero_of_not_le_left _ _ _
            (by rwa [ofPartition_shapePartition, YoungDiagram.ofPartition_toPartition]),
          Nat.cast_zero, smul_zero]
      · exact TauCeti.SymmetricFunction.hallInner_of_of_of_ne (Ne.symm hdeg) _ _
end StableLittlewoodRichardson

/-! ### 3. Kostka Unitriangularity and Integral Inverse Kostka Transition -/

section KostkaTriangularity
private theorem sum_univ_eq_add_sum_filter {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : n.Partition → M) (μ : n.Partition) (p : n.Partition → Prop) [DecidablePred p]
    (hp : ∀ ν, p ν → ν ≠ μ) (h0 : ∀ ν, ν ≠ μ → ¬ p ν → f ν = 0) :
    ∑ ν : n.Partition, f ν = f μ + ∑ ν ∈ Finset.univ.filter p, f ν := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ μ)]
  refine congrArg (f μ + ·) (Finset.sum_subset (fun ν hν ↦ Finset.mem_erase.mpr
    ⟨hp ν (Finset.mem_filter.mp hν).2, Finset.mem_univ ν⟩) fun ν hν hn ↦ h0 ν
    (Finset.mem_erase.mp hν).1 fun h ↦ hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).symm

/-- **Unitriangularity of complete homogeneous functions in the Schur basis**:
$h_\mu = s_\mu + \sum_{\nu \triangleright \mu} K_{\nu,\mu} s_\nu$ in $\Lambda_R^n$. -/
theorem stableHsymmPart_eq_stableSchur_add_sum_strictlyDominates {R : Type*} [CommSemiring R]
    {n : ℕ} (μ : n.Partition) :
    stableHsymmPart R μ = stableSchur R μ +
      ∑ ν ∈ Finset.univ.filter (fun ν : n.Partition ↦ ν.StrictlyDominates μ),
        (kostkaNumber ν μ : R) • stableSchur R ν := by
  rw [stableHsymmPart_eq_sum_kostkaNumber_smul_stableSchur, sum_univ_eq_add_sum_filter _ μ _
      (fun _ h ↦ (Nat.Partition.strictlyDominates_iff.mp h).2) (fun ν hne hnp ↦ by
        rw [kostkaNumber_eq_zero_of_not_dominates fun hd ↦
          hnp (Nat.Partition.strictlyDominates_iff.mpr ⟨hd, hne⟩), Nat.cast_zero, zero_smul]),
    kostkaNumber_self, Nat.cast_one, one_smul]

/-- **Unitriangularity of Schur functions in the monomial basis**:
$s_\mu = m_\mu + \sum_{\mu \triangleright \nu} K_{\mu,\nu} m_\nu$ in $\Lambda_R^n$. -/
theorem stableSchur_eq_stableMsymm_add_sum_strictlyDominates {R : Type*} [CommSemiring R]
    {n : ℕ} (μ : n.Partition) :
    stableSchur R μ = stableMsymm R μ +
      ∑ ν ∈ Finset.univ.filter (fun ν : n.Partition ↦ μ.StrictlyDominates ν),
        (kostkaNumber μ ν : R) • stableMsymm R ν := by
  rw [stableSchur_eq_sum_kostkaNumber_smul_stableMsymm, sum_univ_eq_add_sum_filter _ μ _
      (fun _ h ↦ (Nat.Partition.strictlyDominates_iff.mp h).2.symm) (fun ν hne hnp ↦ by
        rw [kostkaNumber_eq_zero_of_not_dominates fun hd ↦
            hnp (Nat.Partition.strictlyDominates_iff.mpr ⟨hd, hne.symm⟩),
          Nat.cast_zero, zero_smul]),
    kostkaNumber_self, Nat.cast_one, one_smul]

private theorem strictlyDominates_card_lt {n : ℕ} {ξ μ : n.Partition}
    (h : ξ.StrictlyDominates μ) :
    (Finset.univ.filter fun η : n.Partition ↦ η.StrictlyDominates ξ).card <
      (Finset.univ.filter fun η : n.Partition ↦ η.StrictlyDominates μ).card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨fun _ hη ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Trans.trans (Finset.mem_filter.mp hη).2 h⟩,
      fun heq ↦ by
        have hm : ξ ∈ Finset.univ.filter fun η : n.Partition ↦ η.StrictlyDominates μ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [← heq] at hm; exact irrefl ξ (Finset.mem_filter.mp hm).2⟩)

private theorem exists_inverseKostka_int_aux : ∀ (k : ℕ) {n : ℕ} (μ : n.Partition),
    (Finset.univ.filter fun η : n.Partition ↦ η.StrictlyDominates μ).card = k →
    ∃ c : n.Partition → ℤ, (∀ ν, ¬ ν.StrictlyDominates μ → c ν = 0) ∧
      stableSchur ℤ μ = stableHsymmPart ℤ μ + ∑ ν : n.Partition, c ν • stableHsymmPart ℤ ν := by
  classical
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro n μ hk; let S := Finset.univ.filter fun ξ : n.Partition ↦ ξ.StrictlyDominates μ
    choose c hc0 hceq using fun ξ : S ↦
      ih _ (hk ▸ strictlyDominates_card_lt (Finset.mem_filter.mp ξ.property).2) ξ.val rfl
    let d (ξ : S) (ν : n.Partition) : ℤ := if ν = ξ.val then 1 else c ξ ν
    refine ⟨fun ν ↦ ∑ ξ : S, -(kostkaNumber ξ.val μ : ℤ) * d ξ ν, fun ν hν ↦
      Finset.sum_eq_zero fun ξ _ ↦ ?_, ?_⟩
    · have hne : ν ≠ ξ.val := fun heq ↦ hν (heq ▸ (Finset.mem_filter.mp ξ.property).2)
      simp [d, hne, hc0 ξ ν fun hd ↦ hν (Trans.trans hd (Finset.mem_filter.mp ξ.property).2)]
    · have hbase := stableHsymmPart_eq_stableSchur_add_sum_strictlyDominates (R := ℤ) μ
      have hsch : stableSchur ℤ μ = stableHsymmPart ℤ μ +
          ∑ ξ : S, (-(kostkaNumber ξ.val μ : ℤ)) • stableSchur ℤ ξ.val := by
        rw [eq_sub_of_add_eq hbase.symm, sub_eq_add_neg, ← Finset.sum_coe_sort S,
          ← Finset.sum_neg_distrib]
        exact congrArg (stableHsymmPart ℤ μ + ·)
          (Finset.sum_congr rfl fun _ _ ↦ (neg_smul _ _).symm)
      have hrw (ξ : S) : stableSchur ℤ ξ.val = ∑ ν : n.Partition, d ξ ν • stableHsymmPart ℤ ν := by
        rw [hceq ξ, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ξ.val),
          ← Finset.add_sum_erase Finset.univ (fun ν ↦ d ξ ν • stableHsymmPart ℤ ν)
            (Finset.mem_univ ξ.val), hc0 ξ ξ.val (irrefl _), zero_smul, zero_add]
        simp only [d, ↓reduceIte, one_smul]; exact congrArg (stableHsymmPart ℤ ξ.val + ·)
          (Finset.sum_congr rfl fun ν hν ↦ by rw [ite_eq_right (Finset.mem_erase.mp hν).1])
      rw [hsch]; refine congrArg (stableHsymmPart ℤ μ + ·) ?_
      simp_rw [hrw, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ν _ ↦ by simp only [Finset.sum_smul]

private theorem stableSymmetricSubmodule_intCast_eq_of_eq {R : Type*} [CommRing R] {n : ℕ}
    {c : n.Partition → ℤ} {μ : n.Partition}
    (h : stableSchur ℤ μ = stableHsymmPart ℤ μ + ∑ ν ∈ Finset.univ.filter
      (fun ν : n.Partition ↦ ν.StrictlyDominates μ), c ν • stableHsymmPart ℤ ν) :
    stableSchur R μ = stableHsymmPart R μ + ∑ ν ∈ Finset.univ.filter
      (fun ν : n.Partition ↦ ν.StrictlyDominates μ), c ν • stableHsymmPart R ν :=
  TauCeti.stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
    have hd := congrArg (fun f ↦ MvPolynomial.map (Int.castRingHom R)
      (TauCeti.stableSymmetricProj ℤ n d f : MvPolynomial (Fin d) ℤ)) h
    have hh (ν : n.Partition) : MvPolynomial.map (Int.castRingHom R)
        (MvPolynomial.hsymmPart (Fin d) ℤ ν) = MvPolynomial.hsymmPart (Fin d) R ν := by
      simp [MvPolynomial.hsymmPart, map_multiset_prod, Multiset.map_map, MvPolynomial.map_hsymm]
    simpa [coe_stableSymmetricProj_stableSchur, TauCeti.map_schurPoly,
      coe_stableSymmetricProj_stableHsymmPart, hh] using hd

/-- **Integral inverse Kostka expansion**: for every partition $\mu \vdash n$, every Schur
function $s_\mu \in \Lambda_R^n$ over any commutative ring `R` is a $\mathbb{Z}$-linear
combination of complete homogeneous functions $h_\nu$ with $\nu \unrhd \mu$ and leading
coefficient $1$ at $\nu = \mu$. -/
theorem exists_inverseKostka_stableSchur_eq_sum_stableHsymmPart {R : Type*} [CommRing R]
    {n : ℕ} (μ : n.Partition) :
    ∃ c : n.Partition → ℤ, stableSchur R μ = stableHsymmPart R μ +
      ∑ ν ∈ Finset.univ.filter (fun ν : n.Partition ↦ ν.StrictlyDominates μ),
        c ν • stableHsymmPart R ν := by
  obtain ⟨c, hc0, hceq⟩ := exists_inverseKostka_int_aux _ μ rfl
  refine ⟨c, stableSymmetricSubmodule_intCast_eq_of_eq ?_⟩
  rw [hceq]; refine congrArg (stableHsymmPart ℤ μ + ·) (Finset.sum_subset
    (Finset.filter_subset _ _) fun ν _ hn ↦ by
      rw [hc0 ν fun hd ↦ hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩), zero_smul]).symm

private theorem sum_strictlyDominates_repr_stableHsymmPart (S : Type*) [CommRing S] {n : ℕ}
    (c : n.Partition → ℤ) (μ ν : n.Partition) :
    (∑ κ ∈ Finset.univ.filter (fun κ : n.Partition ↦ κ.StrictlyDominates μ),
      ((stableHsymmBasis S n).repr (c κ • stableHsymmPart S κ)) ν) =
      if ν.StrictlyDominates μ then (c ν : S) else 0 := by
  simp only [← Int.cast_smul_eq_zsmul S, map_smul, smul_apply,
    TauCeti.stableHsymmBasis_repr_stableHsymmPart, Finsupp.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Diagonal coordinate of `stableSchur R μ` in `TauCeti.stableHsymmBasis R n` is `1`. -/
theorem stableHsymmBasis_repr_stableSchur_self {R : Type*} [CommRing R] {n : ℕ}
    (μ : n.Partition) : (stableHsymmBasis R n).repr (stableSchur R μ) μ = 1 := by
  obtain ⟨c, hc⟩ := exists_inverseKostka_stableSchur_eq_sum_stableHsymmPart (R := R) μ
  rw [hc, map_add, map_sum, add_apply, sum_apply,
    TauCeti.stableHsymmBasis_repr_stableHsymmPart, Finsupp.single_eq_same,
    sum_strictlyDominates_repr_stableHsymmPart, ite_eq_right (irrefl μ), add_zero]

/-- Upper unitriangularity in `TauCeti.stableHsymmBasis`: if `¬ ν.Dominates μ`, then the
`ν`-coordinate of `stableSchur R μ` in `stableHsymmBasis R n` vanishes. -/
theorem stableHsymmBasis_repr_stableSchur_eq_zero_of_not_dominates {R : Type*} [CommRing R]
    {n : ℕ} {μ ν : n.Partition} (h : ¬ ν.Dominates μ) :
    (stableHsymmBasis R n).repr (stableSchur R μ) ν = 0 := by
  obtain ⟨c, hc⟩ := exists_inverseKostka_stableSchur_eq_sum_stableHsymmPart (R := R) μ
  have hne : μ ≠ ν := fun heq ↦ h (heq ▸ Nat.Partition.dominates_refl μ)
  have hns : ¬ ν.StrictlyDominates μ := fun hs ↦ h (Nat.Partition.strictlyDominates_iff.mp hs).1
  rw [hc, map_add, map_sum, add_apply, sum_apply,
    TauCeti.stableHsymmBasis_repr_stableHsymmPart, Finsupp.single_apply, ite_eq_right hne.symm,
    sum_strictlyDominates_repr_stableHsymmPart, ite_eq_right hns, zero_add]

/-- Coordinates of `stableSchur R μ` in `stableHsymmBasis R n` are the ring images of the
integral inverse Kostka numbers `(stableHsymmBasis ℤ n).repr (stableSchur ℤ μ) ν`. -/
theorem stableHsymmBasis_repr_stableSchur_eq_intCast {R : Type*} [CommRing R] {n : ℕ}
    (μ ν : n.Partition) : (stableHsymmBasis R n).repr (stableSchur R μ) ν =
      ((stableHsymmBasis ℤ n).repr (stableSchur ℤ μ) ν : R) := by
  obtain ⟨c, hcZ⟩ := exists_inverseKostka_stableSchur_eq_sum_stableHsymmPart (R := ℤ) μ
  have hcR := stableSymmetricSubmodule_intCast_eq_of_eq (R := R) hcZ
  rw [hcZ, hcR, map_add, map_add, map_sum, map_sum, add_apply, add_apply,
    sum_apply, sum_apply,
    TauCeti.stableHsymmBasis_repr_stableHsymmPart, TauCeti.stableHsymmBasis_repr_stableHsymmPart,
    Finsupp.single_apply, Finsupp.single_apply,
    sum_strictlyDominates_repr_stableHsymmPart ℤ c μ ν,
    sum_strictlyDominates_repr_stableHsymmPart R c μ ν]
  push_cast; split_ifs <;> simp

/-- **Integral expansion of `s_μ` in the `h_ν` basis** over any commutative ring `R`. -/
theorem stableSchur_eq_sum_int_stableHsymmPart {R : Type*} [CommRing R] {n : ℕ}
    (μ : n.Partition) :
    stableSchur R μ = ∑ ν : n.Partition,
      ((stableHsymmBasis ℤ n).repr (stableSchur ℤ μ) ν) • stableHsymmPart R ν := by
  conv_lhs => rw [← (stableHsymmBasis R n).sum_repr (stableSchur R μ)]
  exact Finset.sum_congr rfl fun ν _ ↦ by
    rw [stableHsymmBasis_apply, stableHsymmBasis_repr_stableSchur_eq_intCast,
      Int.cast_smul_eq_zsmul R]

/-- **Explicit unitriangular inverse Kostka formula**:
$s_\mu = h_\mu + \sum_{\nu \triangleright \mu} K^{-1}_{\nu,\mu}\, h_\nu$ with canonical
$\mathbb{Z}$-coefficients $K^{-1}_{\nu,\mu} = [h_\nu](s_\mu) \in \mathbb{Z}$. -/
theorem stableSchur_eq_stableHsymmPart_add_sum_strictlyDominates {R : Type*} [CommRing R]
    {n : ℕ} (μ : n.Partition) :
    stableSchur R μ = stableHsymmPart R μ +
      ∑ ν ∈ Finset.univ.filter (fun ν : n.Partition ↦ ν.StrictlyDominates μ),
        ((stableHsymmBasis ℤ n).repr (stableSchur ℤ μ) ν) • stableHsymmPart R ν := by
  rw [stableSchur_eq_sum_int_stableHsymmPart, sum_univ_eq_add_sum_filter _ μ _
      (fun _ h ↦ (Nat.Partition.strictlyDominates_iff.mp h).2) (fun ν hne hnp ↦ by
        rw [stableHsymmBasis_repr_stableSchur_eq_zero_of_not_dominates fun hd ↦ hnp
          (Nat.Partition.strictlyDominates_iff.mpr ⟨hd, hne⟩), zero_smul]),
    stableHsymmBasis_repr_stableSchur_self, one_smul]
end KostkaTriangularity

/-! ### 4. Concrete Non-Degenerate and Boundary Witnesses -/

section ConcreteWitnesses
/-- The partition `(3, 2, 1) ⊢ 6`. -/
def threeTwoOne : (6 : ℕ).Partition := Nat.Partition.ofSums 6 {3, 2, 1} (by simp)

/-- Definitional expansion of `SymmetricFunction.threeTwoOne`. -/
theorem threeTwoOne_def : threeTwoOne = Nat.Partition.ofSums 6 {3, 2, 1} (by simp) := (rfl)

/-- The parts multiset of `SymmetricFunction.threeTwoOne` is `{3, 2, 1}`. -/
@[simp, grind =] theorem threeTwoOne_parts : threeTwoOne.parts = {3, 2, 1} := by
  simp [threeTwoOne_def, Multiset.filter_eq_self]

private lemma sort_parts_threeTwoOne : threeTwoOne.parts.sort (· ≥ ·) = [3, 2, 1] := by
  rw [threeTwoOne_parts, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp),
    Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]

private lemma rowLen_threeTwoOne (i : ℕ) : (YoungDiagram.ofPartition threeTwoOne).rowLen i =
    ([3, 2, 1] : List ℕ).getD i 0 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_threeTwoOne]

private lemma rowLen_twoOne (i : ℕ) :
    (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).rowLen i =
      ([2, 1] : List ℕ).getD i 0 := by
  rw [YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]

private lemma mem_sdiff_threeTwoOne_twoOne (i j : ℕ) :
    (i, j) ∈ (YoungDiagram.ofPartition threeTwoOne).cells \
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).cells ↔
      (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) := by
  simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    rowLen_threeTwoOne, rowLen_twoOne]
  rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;> simp

private lemma card_filter_triple {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (p : α → Prop) [DecidablePred p] :
    ({x ∈ ({a, b, c} : Finset α) | p x}).card =
      (if p a then 1 else 0) + (if p b then 1 else 0) + (if p c then 1 else 0) := by
  simp only [Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> simp [Finset.card_insert_of_notMem, *]

private def mkLRFun (b : Bool) (i j : ℕ) : ℕ :=
  if i = 0 ∧ j = 2 then 0 else if i = 1 ∧ j = 1 then (if b then 1 else 0)
  else if i = 2 ∧ j = 0 then (if b then 0 else 1) else 0

/-- **Non-trivial Littlewood–Richardson multiplicity witness**:
$c^{(3,2,1)}_{(2,1),(2,1)} = 2$. -/
theorem littlewoodRichardsonCoeff_twoOne_twoOne_threeTwoOne :
    littlewoodRichardsonCoeff (TauCeti.Nat.Partition.singletonSecondRow 1)
      (TauCeti.Nat.Partition.singletonSecondRow 1) threeTwoOne = 2 := by
  rw [littlewoodRichardsonCoeff_def]
  let inner := YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)
  let outer := YoungDiagram.ofPartition threeTwoOne
  have hle : inner ≤ outer := fun ⟨i, j⟩ ↦ by
    simp only [inner, outer, YoungDiagram.mem_iff_lt_rowLen, rowLen_twoOne, rowLen_threeTwoOne]
    rcases i with _ | _ | i <;> simp <;> omega
  have hcol : outer.colLen 0 = 3 := by
    rw [YoungDiagram.colLen_zero_ofPartition, threeTwoOne_parts]; decide
  have hcells : outer.cells \ inner.cells = {(0, 2), (1, 1), (2, 0)} := by
    ext ⟨i, j⟩
    simpa [Finset.mem_insert, Finset.mem_singleton] using mem_sdiff_threeTwoOne_twoOne i j
  let mkLR (b : Bool) : LRTableau inner outer inner :=
    let S : TauCeti.SkewSemistandardYoungTableau inner outer :=
      { entry := mkLRFun b, le := hle
        row_weak' := fun {i j₁ j₂} hj h₁ h₂ ↦ by
          have hm₁ := (mem_sdiff_threeTwoOne_twoOne i j₁).mp
            (Finset.mem_sdiff.mpr ⟨outer.up_left_mem le_rfl hj.le h₂, h₁⟩)
          have hm₂ := (mem_sdiff_threeTwoOne_twoOne i j₂).mp
            (Finset.mem_sdiff.mpr ⟨h₂, mt (inner.up_left_mem le_rfl hj.le) h₁⟩)
          rcases hm₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hm₂ with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        col_strict' := fun {i₁ i₂ j} hi h₁ h₂ ↦ by
          have hm₁ := (mem_sdiff_threeTwoOne_twoOne i₁ j).mp
            (Finset.mem_sdiff.mpr ⟨outer.up_left_mem hi.le le_rfl h₂, h₁⟩)
          have hm₂ := (mem_sdiff_threeTwoOne_twoOne i₂ j).mp
            (Finset.mem_sdiff.mpr ⟨h₂, mt (inner.up_left_mem hi.le le_rfl) h₁⟩)
          rcases hm₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hm₂ with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        zeros_inner' := fun {i j} h ↦ by
          have hm := hcells ▸ Finset.notMem_sdiff_of_mem_right h
          dsimp [mkLRFun]; split_ifs <;> simp_all
        zeros' := fun {i j} h ↦ by
          have hm := hcells ▸ Finset.notMem_sdiff_of_notMem_left h
          dsimp [mkLRFun]; split_ifs <;> simp_all }
    have hS (i j : ℕ) : S i j = mkLRFun b i j := rfl
    have hcont : ⇑S.content = inner.rowLen := funext fun k ↦ by
      rw [TauCeti.SkewSemistandardYoungTableau.content_apply, hcells,
        card_filter_triple (by decide) (by decide) (by decide), rowLen_twoOne]
      cases b <;> rcases k with _ | _ | k <;> simp [hS, mkLRFun]
    have hlat : S.readingWord.IsLatticeWord := by
      have hread : S.readingWord = if b then [0, 1, 0] else [0, 0, 1] := by
        rw [TauCeti.SkewSemistandardYoungTableau.readingWord_def, hcol,
          show List.range 3 = [0, 1, 2] from rfl]
        dsimp only [inner, outer]; simp only [List.flatMap_cons, List.flatMap_nil,
          List.append_nil, TauCeti.SkewSemistandardYoungTableau.rowReadingWord_def,
          rowLen_twoOne, rowLen_threeTwoOne]
        change ([2].map (mkLRFun b 0)).reverse ++
            (([1].map (mkLRFun b 1)).reverse ++ ([0].map (mkLRFun b 2)).reverse) = _
        cases b <;> rfl
      have h0 : ([0] : List ℕ).IsLatticeWord :=
        List.isLatticeWord_append_singleton.mpr ⟨List.isLatticeWord_nil, by simp⟩
      cases b <;> rw [hread]
      · exact List.isLatticeWord_append_singleton.mpr
          ⟨List.isLatticeWord_append_singleton.mpr ⟨h0, by simp⟩, by intro _ h; cases h; decide⟩
      · exact List.isLatticeWord_append_singleton.mpr
          ⟨List.isLatticeWord_append_singleton.mpr ⟨h0, by intro _ h; cases h; decide⟩, by simp⟩
    ⟨S, hcont, hlat⟩
  have heq_cells (T : LRTableau inner outer inner) :
      T.val 0 2 = 0 ∧ ((T.val 1 1 = 1 ∧ T.val 2 0 = 0) ∨ (T.val 1 1 = 0 ∧ T.val 2 0 = 1)) := by
    have h02 : T.val 0 2 = 0 := Nat.eq_zero_of_le_zero (TauCeti.LRTableau.entry_le T 0 2)
    have hlt1 : T.val 1 1 < 2 := by have := TauCeti.LRTableau.entry_le T 1 1; omega
    have hlt2 : T.val 2 0 < 2 := by
      by_contra hnot
      have h0 : T.val.content (T.val 2 0) = 0 := by
        rw [T.property.1, rowLen_twoOne]; exact List.getD_eq_default _ _ (by simp; omega)
      rw [TauCeti.SkewSemistandardYoungTableau.content_apply, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff] at h0
      exact h0 ((mem_sdiff_threeTwoOne_twoOne 2 0).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))) rfl
    have hc1 : T.val.content 1 = 1 := by rw [T.property.1, rowLen_twoOne]; rfl
    rw [TauCeti.SkewSemistandardYoungTableau.content_apply, hcells,
      card_filter_triple (by decide) (by decide) (by decide)] at hc1
    rcases (by omega : T.val 1 1 = 0 ∨ T.val 1 1 = 1) with h1 | h1 <;>
      rcases (by omega : T.val 2 0 = 0 ∨ T.val 2 0 = 1) with h2 | h2 <;> simp [h02, h1, h2] at hc1 ⊢
  have hmk (b i j) : (mkLR b).val i j = mkLRFun b i j := rfl
  let e : LRTableau inner outer inner ≃ Bool :=
    { toFun := fun T ↦ decide (T.val 1 1 = 1), invFun := mkLR
      left_inv := fun T ↦ Subtype.ext (TauCeti.SkewSemistandardYoungTableau.ext fun i j ↦ by
        obtain ⟨h02, hcases⟩ := heq_cells T
        by_cases hmem : (i, j) ∈ outer.cells \ inner.cells
        · rw [mem_sdiff_threeTwoOne_twoOne] at hmem; change (mkLR _).val i j = T.val i j; rw [hmk]
          rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [mkLRFun, h02, h1, h2]
        · rw [T.val.zeros_of_notMem_sdiff hmem, (mkLR _).val.zeros_of_notMem_sdiff hmem])
      right_inv := fun b ↦ by
        change decide ((mkLR b).val 1 1 = 1) = b; rw [hmk]; cases b <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- **Pieri witness in `S_4`**: $c^{(2,2)}_{(2),(2)} = 1$. -/
theorem littlewoodRichardsonCoeff_two_two_twoTwo :
    littlewoodRichardsonCoeff (Nat.Partition.indiscrete 2) (Nat.Partition.indiscrete 2)
      _root_.Nat.Partition.twoTwo = 1 := by
  rw [littlewoodRichardsonCoeff_indiscrete,
    ite_eq_left _root_.Nat.Partition.interlacedBy_twoTwo_indiscrete_two]

private def mkSSYTFun (b : Bool) (i j : ℕ) : ℕ :=
  if i = 0 ∧ j = 0 then 0 else if i = 0 ∧ j = 1 then (if b then 1 else 2)
  else if i = 1 ∧ j = 0 then (if b then 2 else 1) else 0

/-- **Non-trivial Kostka multiplicity witness**: $K_{(2,1),(1,1,1)} = 2$. -/
theorem kostkaNumber_singletonSecondRow_one_ones_three :
    kostkaNumber (TauCeti.Nat.Partition.singletonSecondRow 1)
      (TauCeti.Nat.Partition.ones 3) = 2 := by
  rw [kostkaNumber_def, TauCeti.diagramKostkaNumber_def]
  let sh := YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)
  let ones3 := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 3)
  have hsh_cells : sh.cells = {(0, 0), (0, 1), (1, 0)} := by
    ext ⟨i, j⟩; simp only [sh, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      rowLen_twoOne, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp
  have hones_rowLen (k : ℕ) : ones3.rowLen k = if k < 3 then 1 else 0 := by
    have hsort : (TauCeti.Nat.Partition.ones 3).parts.sort (· ≥ ·) = [1, 1, 1] := by
      rw [TauCeti.Nat.Partition.ones_parts, Multiset.replicate_succ, Multiset.replicate_succ,
        Multiset.replicate_one, Multiset.sort_cons _ _ _ (by simp),
        Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]
    rw [YoungDiagram.rowLen_ofPartition, hsort]; rcases k with _ | _ | _ | k <;> simp
  let mkSSYT (b : Bool) :
      { T : _root_.SemistandardYoungTableau sh // ⇑T.content = ones3.rowLen } :=
    let T : _root_.SemistandardYoungTableau sh :=
      { entry := mkSSYTFun b
        row_weak' := fun {i j₁ j₂} hj h₂ ↦ by
          have h₂' : (i, j₂) ∈ sh.cells := h₂; rw [hsh_cells] at h₂'
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h₂'
          rcases h₂' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> try omega
          obtain rfl : j₁ = 0 := (by omega); cases b <;> simp [mkSSYTFun]
        col_strict' := fun {i₁ i₂ j} hi h₂ ↦ by
          have h₂' : (i₂, j) ∈ sh.cells := h₂; rw [hsh_cells] at h₂'
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h₂'
          rcases h₂' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> try omega
          obtain rfl : i₁ = 0 := (by omega); cases b <;> simp [mkSSYTFun]
        zeros' := fun {i j} hn ↦ by
          have hn' : (i, j) ∉ sh.cells := hn; rw [hsh_cells] at hn'
          dsimp [mkSSYTFun]; split_ifs <;> simp_all }
    have hT (i j : ℕ) : T i j = mkSSYTFun b i j := rfl
    ⟨T, funext fun k ↦ by
      rw [SemistandardYoungTableau.content_apply, hsh_cells,
        card_filter_triple (by decide) (by decide) (by decide), hones_rowLen]
      cases b <;> rcases k with _ | _ | _ | k <;> simp [hT, mkSSYTFun]⟩
  have hchar (T : { T : _root_.SemistandardYoungTableau sh // ⇑T.content = ones3.rowLen }) :
      T.val 0 0 = 0 ∧ ((T.val 0 1 = 1 ∧ T.val 1 0 = 2) ∨ (T.val 0 1 = 2 ∧ T.val 1 0 = 1)) := by
    have h01 :=
      T.val.row_weak (i := 0) zero_lt_one (by rw [← YoungDiagram.mem_cells, hsh_cells]; simp)
    have h10 := T.val.col_strict (j := 0) zero_lt_one
      (by rw [← YoungDiagram.mem_cells, hsh_cells]; simp)
    have hmem (k : ℕ) (hk : k < 3) :
        ∃ c ∈ ({(0, 0), (0, 1), (1, 0)} : Finset (ℕ × ℕ)), T.val c.1 c.2 = k := by
      have hc : T.val.content k = 1 := by rw [T.property, hones_rowLen]; simp [hk]
      rw [SemistandardYoungTableau.content_apply, hsh_cells] at hc
      obtain ⟨c, hc'⟩ := Finset.card_pos.mp (by rw [hc]; decide)
      exact ⟨c, (Finset.mem_filter.mp hc').1, (Finset.mem_filter.mp hc').2⟩
    obtain ⟨c0, hc0m, hc0v⟩ := hmem 0 (by decide); obtain ⟨c1, hc1m, hc1v⟩ := hmem 1 (by decide)
    obtain ⟨c2, hc2m, hc2v⟩ := hmem 2 (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc0m hc1m hc2m
    have h00 : T.val 0 0 = 0 := by rcases hc0m with rfl | rfl | rfl <;> (dsimp at hc0v; omega)
    refine ⟨h00, ?_⟩
    rcases hc1m with rfl | rfl | rfl <;> rcases hc2m with rfl | rfl | rfl <;> simp_all
  have hmk (b i j) : (mkSSYT b).val i j = mkSSYTFun b i j := rfl
  let e : { T : _root_.SemistandardYoungTableau sh // ⇑T.content = ones3.rowLen } ≃ Bool :=
    { toFun := fun T ↦ decide (T.val 0 1 = 1), invFun := mkSSYT
      left_inv := fun T ↦ Subtype.ext (_root_.SemistandardYoungTableau.ext fun i j ↦ by
        obtain ⟨h00, hcases⟩ := hchar T
        by_cases hm : (i, j) ∈ sh
        · have hm' : (i, j) ∈ sh.cells := hm; rw [hsh_cells] at hm'
          change (mkSSYT _).val i j = T.val i j; rw [hmk]
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm'
          rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [mkSSYTFun, h00, h1, h2]
        · rw [T.val.zeros hm, (mkSSYT _).val.zeros hm])
      right_inv := fun b ↦ by
        change decide ((mkSSYT b).val 0 1 = 1) = b; rw [hmk]; cases b <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- **Concrete `3 × 3` Jacobi–Trudi witness** for $s_{(2,1)}$ in `TauCeti.SymmetricFunction R`. -/
theorem of_stableSchur_singletonSecondRow_one_eq_det_fin_three (R : Type*) [CommRing R] :
    (DirectSum.of _ 3 (stableSchur R (TauCeti.Nat.Partition.singletonSecondRow 1)) :
        TauCeti.SymmetricFunction R) =
      (Matrix.of fun i j : Fin 3 ↦
        TauCeti.SymmetricFunction.hsymmInt R
          (([2, 1, 0].getD i.val 0 : ℤ) - (i : ℕ) + (j : ℕ))).det := by
  have hcard : (TauCeti.Nat.Partition.singletonSecondRow 1).parts.card ≤ 3 := by
    rw [TauCeti.Nat.Partition.singletonSecondRow_parts]; decide
  rw [TauCeti.SymmetricFunction.of_stableSchur_eq_det_hsymmInt (R := R) _ hcard]
  congr 1; ext i j : 1; simp only [Matrix.of_apply, rowLen_twoOne]; fin_cases i <;> simp

/-- **Concrete inverse Kostka identity**: $s_{(2,1)} = h_{(2,1)} - h_{(3)}$ in
`TauCeti.stableSymmetricSubmodule R 3`. -/
theorem stableSchur_singletonSecondRow_one (R : Type*) [CommRing R] :
    stableSchur R (TauCeti.Nat.Partition.singletonSecondRow 1) =
      stableHsymmPart R (TauCeti.Nat.Partition.singletonSecondRow 1) -
        stableHsymmPart R (Nat.Partition.indiscrete 3) := by
  have hdet := of_stableSchur_singletonSecondRow_one_eq_det_fin_three R
  rw [Matrix.det_fin_three] at hdet
  simp only [Matrix.of_apply,
    show (([2, 1, 0].getD (0 : Fin 3).val 0 : ℤ) - ((0 : Fin 3) : ℕ) + ((0 : Fin 3) : ℕ)) =
      ((2 : ℕ) : ℤ) from rfl,
    show (([2, 1, 0].getD (1 : Fin 3).val 0 : ℤ) - ((1 : Fin 3) : ℕ) + ((1 : Fin 3) : ℕ)) =
      ((1 : ℕ) : ℤ) from rfl,
    show (([2, 1, 0].getD (2 : Fin 3).val 0 : ℤ) - ((2 : Fin 3) : ℕ) + ((2 : Fin 3) : ℕ)) =
      0 from rfl,
    show (([2, 1, 0].getD (0 : Fin 3).val 0 : ℤ) - ((0 : Fin 3) : ℕ) + ((1 : Fin 3) : ℕ)) =
      ((3 : ℕ) : ℤ) from rfl,
    show (([2, 1, 0].getD (1 : Fin 3).val 0 : ℤ) - ((1 : Fin 3) : ℕ) + ((2 : Fin 3) : ℕ)) =
      ((2 : ℕ) : ℤ) from rfl,
    show (([2, 1, 0].getD (2 : Fin 3).val 0 : ℤ) - ((2 : Fin 3) : ℕ) + ((0 : Fin 3) : ℕ)) =
      (-2 : ℤ) from rfl,
    show (([2, 1, 0].getD (0 : Fin 3).val 0 : ℤ) - ((0 : Fin 3) : ℕ) + ((2 : Fin 3) : ℕ)) =
      ((4 : ℕ) : ℤ) from rfl,
    show (([2, 1, 0].getD (1 : Fin 3).val 0 : ℤ) - ((1 : Fin 3) : ℕ) + ((0 : Fin 3) : ℕ)) =
      0 from rfl,
    show (([2, 1, 0].getD (2 : Fin 3).val 0 : ℤ) - ((2 : Fin 3) : ℕ) + ((1 : Fin 3) : ℕ)) =
      (-1 : ℤ) from rfl,
    TauCeti.SymmetricFunction.hsymmInt_of_neg (by decide : (-1 : ℤ) < 0),
    TauCeti.SymmetricFunction.hsymmInt_of_neg (by decide : (-2 : ℤ) < 0),
    TauCeti.SymmetricFunction.hsymmInt_zero, TauCeti.SymmetricFunction.hsymmInt_natCast,
    mul_zero, sub_zero, add_zero, mul_one] at hdet
  have h21 : (DirectSum.of _ 2 (TauCeti.stableHsymm R 2) : TauCeti.SymmetricFunction R) *
      DirectSum.of _ 1 (TauCeti.stableHsymm R 1) =
      DirectSum.of _ 3 (stableHsymmPart R (TauCeti.Nat.Partition.singletonSecondRow 1)) := by
    rw [TauCeti.SymmetricFunction.of_stableHsymmPart,
      TauCeti.Nat.Partition.singletonSecondRow_parts, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
  rw [h21, ← TauCeti.stableHsymmPart_indiscrete R 3] at hdet
  simpa only [DirectSum.of_eq_same, DirectSum.sub_apply] using
    congrArg (fun f : TauCeti.SymmetricFunction R ↦ f 3) hdet

private lemma univ_partition_three :
    (Finset.univ : Finset (3 : ℕ).Partition) =
      {Nat.Partition.indiscrete 3, TauCeti.Nat.Partition.singletonSecondRow 1,
        TauCeti.Nat.Partition.ones 3} := by
  ext ν
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hs := Multiset.pairwise_sort ν.parts (· ≥ ·)
  have hp : ∀ x ∈ ν.parts.sort (· ≥ ·), 0 < x :=
    fun _ hx ↦ ν.parts_pos ((Multiset.mem_sort _).mp hx)
  have hsum : (ν.parts.sort (· ≥ ·)).sum = 3 := ν.sum_sort_parts
  have hlist : ν.parts.sort (· ≥ ·) = [3] ∨ ν.parts.sort (· ≥ ·) = [2, 1] ∨
      ν.parts.sort (· ≥ ·) = [1, 1, 1] := by
    generalize ν.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
    · simp at hsum
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; subst hsum; simp
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq] at hs
      have ha := hp a (by simp); have hb := hp b (by simp)
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      have : a = 2 ∧ b = 1 := by omega
      simp [this.1, this.2]
    · have ha := hp a (by simp); have hb := hp b (by simp); have hc := hp c (by simp)
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      have : a = 1 ∧ b = 1 ∧ c = 1 := by omega
      simp [this.1, this.2.1, this.2.2]
    · have ha := hp a (by simp); have hb := hp b (by simp)
      have hc := hp c (by simp); have hd := hp d (by simp)
      simp only [List.sum_cons] at hsum; omega
  rcases hlist with h3 | h21 | h111
  · left; exact Nat.Partition.ext <| by
      rw [← Multiset.sort_eq ν.parts (· ≥ ·), h3, Nat.Partition.indiscrete_parts (by decide)]; rfl
  · right; left; exact Nat.Partition.ext <| by
      rw [← Multiset.sort_eq ν.parts (· ≥ ·), h21,
        TauCeti.Nat.Partition.singletonSecondRow_parts]
      rfl
  · right; right; exact Nat.Partition.ext <| by
      rw [← Multiset.sort_eq ν.parts (· ≥ ·), h111, TauCeti.Nat.Partition.ones_parts]; rfl

/-- **Monomial basis expansion of $s_{(2,1)}$**: $s_{(2,1)} = m_{(2,1)} + 2\, m_{(1,1,1)}$ in
`TauCeti.stableSymmetricSubmodule R 3`. -/
theorem stableSchur_singletonSecondRow_one_eq_msymm (R : Type*) [CommSemiring R] :
    stableSchur R (TauCeti.Nat.Partition.singletonSecondRow 1) =
      stableMsymm R (TauCeti.Nat.Partition.singletonSecondRow 1) +
        2 • stableMsymm R (TauCeti.Nat.Partition.ones 3) := by
  rw [stableSchur_eq_sum_kostkaNumber_smul_stableMsymm, univ_partition_three]
  have hne12 : Nat.Partition.indiscrete 3 ≠ TauCeti.Nat.Partition.singletonSecondRow 1 :=
    fun h ↦ by
      have hc := congrArg (fun μ : (3 : ℕ).Partition ↦ μ.parts.card) h
      rw [Nat.Partition.indiscrete_parts (by decide),
        TauCeti.Nat.Partition.singletonSecondRow_parts] at hc
      simp at hc
  have hne13 : Nat.Partition.indiscrete 3 ≠ TauCeti.Nat.Partition.ones 3 := fun h ↦ by
    have hc := congrArg (fun μ : (3 : ℕ).Partition ↦ μ.parts.card) h
    rw [Nat.Partition.indiscrete_parts (by decide), TauCeti.Nat.Partition.ones_parts] at hc
    simp at hc
  have hne23 :
      TauCeti.Nat.Partition.singletonSecondRow 1 ≠ TauCeti.Nat.Partition.ones 3 := fun h ↦ by
    have hc := congrArg (fun μ : (3 : ℕ).Partition ↦ μ.parts.card) h
    rw [TauCeti.Nat.Partition.singletonSecondRow_parts, TauCeti.Nat.Partition.ones_parts] at hc
    simp at hc
  have hk0 :
      kostkaNumber (TauCeti.Nat.Partition.singletonSecondRow 1) (Nat.Partition.indiscrete 3) =
        0 :=
    kostkaNumber_eq_zero_of_not_dominates fun hd ↦
      hne12 (Nat.Partition.dominates_indiscrete_iff.mp hd).symm
  rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23, hk0,
    kostkaNumber_self, kostkaNumber_singletonSecondRow_one_ones_three,
    Nat.cast_zero, zero_smul, zero_add, Nat.cast_one, one_smul,
    Nat.cast_smul_eq_nsmul]

/-- **Elementary basis expansion of $s_{(2,1)}$**: $s_{(2,1)} = e_{(2,1)} - e_{(3)}$ in
`TauCeti.stableSymmetricSubmodule R 3`. -/
theorem stableSchur_singletonSecondRow_one_eq_esymm (R : Type*) [CommRing R] :
    stableSchur R (TauCeti.Nat.Partition.singletonSecondRow 1) =
      TauCeti.stableEsymmPart R (TauCeti.Nat.Partition.singletonSecondRow 1) -
        TauCeti.stableEsymmPart R (Nat.Partition.indiscrete 3) := by
  have h := congrArg (stableOmega R 3) (stableSchur_singletonSecondRow_one R)
  simpa only [TauCeti.stableOmega_stableSchur_singletonSecondRow_one, map_sub,
    TauCeti.stableOmega_stableHsymmPart] using h

/-- **Power-sum basis expansion of $3\, s_{(2,1)}$**: $3\, s_{(2,1)} = p_{(1,1,1)} - p_{(3)}$
in `TauCeti.stableSymmetricSubmodule R 3`. -/
theorem three_smul_stableSchur_singletonSecondRow_one_eq_psum (R : Type*) [CommRing R] :
    3 • stableSchur R (TauCeti.Nat.Partition.singletonSecondRow 1) =
      TauCeti.stablePsumPart R (TauCeti.Nat.Partition.ones 3) -
        TauCeti.stablePsumPart R (Nat.Partition.indiscrete 3) := by
  rw [stableSchur_singletonSecondRow_one_eq_esymm]
  refine TauCeti.stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
  simp only [map_nsmul, map_sub, AddSubmonoidClass.coe_nsmul, Submodule.coe_sub,
    TauCeti.coe_stableSymmetricProj_stableEsymmPart,
    TauCeti.coe_stableSymmetricProj_stablePsumPart]
  set e1 := MvPolynomial.esymm (Fin d) R 1
  set e2 := MvPolynomial.esymm (Fin d) R 2
  set e3 := MvPolynomial.esymm (Fin d) R 3
  set p1 := MvPolynomial.psum (Fin d) R 1
  set p2 := MvPolynomial.psum (Fin d) R 2
  set p3 := MvPolynomial.psum (Fin d) R 3
  have he21 :
      MvPolynomial.esymmPart (Fin d) R (TauCeti.Nat.Partition.singletonSecondRow 1) = e2 * e1 := by
    simp [MvPolynomial.esymmPart, TauCeti.Nat.Partition.singletonSecondRow_parts, e1, e2]
  have he3 : MvPolynomial.esymmPart (Fin d) R (Nat.Partition.indiscrete 3) = e3 := by
    simp [MvPolynomial.esymmPart, e3]
  have hp111 : MvPolynomial.psumPart (Fin d) R (TauCeti.Nat.Partition.ones 3) = p1 ^ 3 := by
    simp [MvPolynomial.psumPart, TauCeti.Nat.Partition.ones_parts, p1]; ring
  have hp3 : MvPolynomial.psumPart (Fin d) R (Nat.Partition.indiscrete 3) = p3 := by
    simp [MvPolynomial.psumPart, p3]
  rw [he21, he3, hp111, hp3, nsmul_eq_mul]
  have h1 : e1 = p1 := by rw [show e1 = MvPolynomial.esymm (Fin d) R 1 from rfl,
    MvPolynomial.esymm_one, ← MvPolynomial.psum_one]
  have h2 : (2 : MvPolynomial (Fin d) R) * e2 = p1 ^ 2 - p2 := by
    have hn := MvPolynomial.mul_esymm_eq_sum (Fin d) R 2
    rw [show ({a ∈ Finset.antidiagonal 2 | a.1 < 2} : Finset (ℕ × ℕ)) = {(0, 2), (1, 1)} by
      decide, Finset.sum_pair (by decide)] at hn
    change _ = (-1) ^ (2 + 1) * ((-1) ^ 0 * MvPolynomial.esymm (Fin d) R 0 * p2 +
      (-1) ^ 1 * e1 * p1) at hn
    simp only [Nat.cast_ofNat, pow_zero, MvPolynomial.esymm_zero, one_mul, pow_one, neg_mul,
      h1] at hn
    linear_combination hn
  have h3 : (3 : MvPolynomial (Fin d) R) * e3 = p3 - p1 * p2 + e2 * p1 := by
    have hn := MvPolynomial.mul_esymm_eq_sum (Fin d) R 3
    rw [show ({a ∈ Finset.antidiagonal 3 | a.1 < 3} : Finset (ℕ × ℕ)) =
        {(0, 3), (1, 2), (2, 1)} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hn
    change _ = (-1) ^ (3 + 1) * ((-1) ^ 0 * MvPolynomial.esymm (Fin d) R 0 * p3 +
      ((-1) ^ 1 * e1 * p2 + (-1) ^ 2 * e2 * p1)) at hn
    simp only [Nat.cast_ofNat, pow_zero, MvPolynomial.esymm_zero, one_mul, pow_one, neg_mul,
      h1] at hn
    linear_combination hn
  calc
    ((3 : ℕ) : MvPolynomial (Fin d) R) * (e2 * e1 - e3)
        = ((2 : MvPolynomial (Fin d) R) * e2) * p1 + e2 * p1 -
            (3 : MvPolynomial (Fin d) R) * e3 := by rw [h1]; push_cast; ring
    _ = (p1 ^ 2 - p2) * p1 + e2 * p1 - (p3 - p1 * p2 + e2 * p1) := by rw [h2, h3]
    _ = p1 ^ 3 - p3 := by ring
end ConcreteWitnesses
end SymmetricFunction
