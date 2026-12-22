module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Finset.Sort
public import TauCeti.Combinatorics.Young.Addable

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Ordered Inside Corners, Outside-Corner Interlacing, and Corner Laurent Polynomials

For a Young diagram `μ` in zero-indexed English coordinates `(row, column)`, its inside corners
(`μ.corners`) are ordered strictly from bottom-left to top-right (`0 ≤ γ₀ < γ₁ < …` and
`ρ₀ > ρ₁ > … ≥ 0`). Extending the 1-indexed corners $(\rho_1, \gamma_1), \dots, (\rho_m, \gamma_m)$
by the integer sentinels $\rho_{m+1} = -1$ and $\gamma_0 = -1$ yields:

1. **Plateau formulas**: on $\gamma_{k-1} < j \le \gamma_k$ ($1 \le k \le m$), column $j$ has
   length $\rho_k + 1$; on $\rho_{k+1} < i \le \rho_k$, row $i$ has length $\gamma_k + 1$.
2. **Outside-corner bijection and covering step**: $k \mapsto (\rho_k + 1, \gamma_{k-1} + 1)$ maps
   $\{1, \dots, m + 1\}$ bijectively onto `μ.addables`; every step $\mu \subseteq \lambda$ with
   $|\mu| + 1 = |\lambda|$ removes a unique ordered inside corner $(\rho_\ell, \gamma_\ell)$ of
   $\lambda$.
3. **2D box and corner Laurent polynomials**: in $\mathrm{AddMonoidAlgebra}\;\mathbb{Z}\;(\mathbb{Z}
   \times \mathbb{Z})$, $C(\mu) = Q(\mu)(1 - r)(1 - s)$ and
   $\overline{C}(\mu) = \overline{Q}(\mu)(1 - r^{-1})(1 - s^{-1})$ satisfy
   $$C(\mu) = 1 + \sum_{k=1}^m r^{\rho_k + 1} s^{\gamma_k + 1}
     - \sum_{k=1}^{m+1} r^{\rho_k + 1} s^{\gamma_{k-1} + 1}$$
   and its dual identity for every `μ` (including `⊥`), verified on $\mu = (3, 2)$.

## Main declarations

- **Laurent algebra operators** (`PaperLib.JackPlancherel`): `laurentMonomial`, `laurentSwapVars`,
  `laurentInvolution`, `laurentEvalR1`, `laurentEvalS1`, `laurentEval11`, `laurentDsAt1`,
  `laurentDrDsAt11`, and their monomial and product-rule identities.
- **Ordered corners and sentinels** (`PaperLib.YoungDiagram`): `isCorner_iff_mem_erase_isLowerSet`,
  `isCorner_iff_rowLen_lt`, `isCorner_iff_colLen_lt`, `isAddable_iff_colLen`, `addables_transpose`,
  `cornerCount`, `orderedCorner`, `orderedCorner_unique_of_strictAnti`, `orderedCornerEquiv`,
  `cornerRowZ`, `cornerColZ`, `prod_corners_eq_prod_Icc`, `sum_corners_eq_sum_Icc`.
- **Plateaus, interlacing, and covering steps** (`PaperLib.YoungDiagram`):
  `colLen_eq_of_cornerColZ_lt_of_le`, `rowLen_eq_of_cornerRowZ_lt_of_le`, `outsideCornerAt`,
  `image_outsideCornerAt_Icc`, `card_addables_eq_cornerCount_add_one`, `prod_addables_eq_prod_Icc`,
  `sum_addables_eq_sum_Icc`, `removedCornerCell`, `removedCornerIdx`, `isCorner_removedCornerCell`,
  `isAddable_removedCornerCell`, `covering_pair_iff_existsUnique_erase_corner`.
- **Box and corner Laurent polynomials** (`PaperLib.YoungDiagram`): `boxPoly`, `dualBoxPoly`,
  `cornerPoly`, `dualCornerPoly`, `laurentInvolution_boxPoly`, `laurentInvolution_cornerPoly`,
  `coeff_cornerPoly`, `coeff_cornerPoly_mem`, `cornerPoly_eq_sum_Icc`,
  `cornerPoly_eq_corners_sub_addables`, `dualCornerPoly_eq_sum_Icc`,
  `dualCornerPoly_eq_corners_sub_addables`, `cornerPoly_transpose`, `dualCornerPoly_transpose`,
  `laurentEval11_cornerPoly`, `card_addables_sub_cornerCount_eq_one`, `laurentDsAt1_cornerPoly`,
  `card_eq_laurentDrDsAt11_cornerPoly`, `card_eq_sum_cornerRowZ_mul_sub_col`,
  `card_eq_sum_sub_row_mul_cornerColZ`, and concrete verifications on $\mu = (3, 2)$.

## References

- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995. DOI: `10.1093/oso/9780198534891.001.0001`.
- R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. **77**
  (1989), 76–115. DOI: `10.1016/0001-8708(89)90015-7`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999.
  DOI: `10.1017/cbo9780511609589`.
- S. V. Kerov, *Anisotropic Young diagrams and Jack symmetric functions*, Funct. Anal. Appl.
  **34** (2000), 41–51. DOI: `10.1007/bf02467066`.
* Kyla Pohl, Ben Young, *Jack combinatorics of the equivariant edge measure*, arXiv:2410.03912
  (2024) (source licensed under CC BY 4.0).
-/

public section
open scoped BigOperators

namespace PaperLib.JackPlancherel

/-- Bivariate Laurent monomial $r^i s^j$ in `AddMonoidAlgebra ℤ (ℤ × ℤ)`. -/
noncomputable def laurentMonomial (i j : ℤ) : AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  AddMonoidAlgebra.single (i, j) 1

/-- Defining equation for `PaperLib.JackPlancherel.laurentMonomial`. -/
theorem laurentMonomial_def (i j : ℤ) :
    laurentMonomial i j = AddMonoidAlgebra.single (i, j) 1 := by rfl

/-- Constant Laurent monomial $r^0 s^0 = 1$. -/
@[simp, grind =] theorem laurentMonomial_zero_zero : laurentMonomial 0 0 = 1 :=
  AddMonoidAlgebra.one_def.symm

/-- Multiplication law $r^{i_1 + i_2} s^{j_1 + j_2} = r^{i_1} s^{j_1} \cdot r^{i_2} s^{j_2}$. -/
theorem laurentMonomial_add (i₁ i₂ j₁ j₂ : ℤ) :
    laurentMonomial (i₁ + i₂) (j₁ + j₂) = laurentMonomial i₁ j₁ * laurentMonomial i₂ j₂ := by
  rw [laurentMonomial_def, laurentMonomial_def, laurentMonomial_def,
    AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, mul_one]

/-- Coefficient evaluation of `laurentMonomial i j` at `(a, b) : ℤ × ℤ`. -/
@[simp, grind =] theorem coeff_laurentMonomial (i j a b : ℤ) :
    (laurentMonomial i j).coeff (a, b) = if (a, b) = (i, j) then 1 else 0 := by
  rw [laurentMonomial_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Automorphism $\sigma : \mathbb{Z}[r^{\pm 1}, s^{\pm 1}] \to \mathbb{Z}[r^{\pm 1}, s^{\pm 1}]$
swapping $r \leftrightarrow s$. -/
noncomputable def laurentSwapVars :
    AddMonoidAlgebra ℤ (ℤ × ℤ) →+* AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ
    { toFun := Prod.swap, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

/-- Evaluation of `laurentSwapVars` on a monomial $r^i s^j$. -/
@[simp, grind =] theorem laurentSwapVars_laurentMonomial (i j : ℤ) :
    laurentSwapVars (laurentMonomial i j) = laurentMonomial j i := by
  simp [laurentSwapVars, laurentMonomial_def]

/-- Involutive ring automorphism $\overline{f}(r, s) = f(r^{-1}, s^{-1})$ on
$\mathbb{Z}[r^{\pm 1}, s^{\pm 1}]$. -/
noncomputable def laurentInvolution :
    AddMonoidAlgebra ℤ (ℤ × ℤ) →+* AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ
    { toFun := fun p ↦ -p, map_zero' := neg_zero,
      map_add' := fun _ _ ↦ by ext <;> simp [add_comm] }

/-- Evaluation of `laurentInvolution` on a monomial $r^i s^j$. -/
@[simp, grind =] theorem laurentInvolution_laurentMonomial (i j : ℤ) :
    laurentInvolution (laurentMonomial i j) = laurentMonomial (-i) (-j) := by
  simp [laurentInvolution, laurentMonomial_def]

/-- Marginal specialization $r = 1$ sending $r^i s^j \mapsto s^j$ in `AddMonoidAlgebra ℤ ℤ`. -/
noncomputable def laurentEvalR1 : AddMonoidAlgebra ℤ (ℤ × ℤ) →+* AddMonoidAlgebra ℤ ℤ :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.snd ℤ ℤ)

/-- Evaluation of `laurentEvalR1` on a monomial $r^i s^j$. -/
@[simp, grind =] theorem laurentEvalR1_laurentMonomial (i j : ℤ) :
    laurentEvalR1 (laurentMonomial i j) = AddMonoidAlgebra.single j 1 := by
  simp [laurentEvalR1, laurentMonomial_def]

/-- Marginal specialization $s = 1$ sending $r^i s^j \mapsto r^i$ in `AddMonoidAlgebra ℤ ℤ`. -/
noncomputable def laurentEvalS1 : AddMonoidAlgebra ℤ (ℤ × ℤ) →+* AddMonoidAlgebra ℤ ℤ :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.fst ℤ ℤ)

/-- Evaluation of `laurentEvalS1` on a monomial $r^i s^j$. -/
@[simp, grind =] theorem laurentEvalS1_laurentMonomial (i j : ℤ) :
    laurentEvalS1 (laurentMonomial i j) = AddMonoidAlgebra.single i 1 := by
  simp [laurentEvalS1, laurentMonomial_def]

/-- Point evaluation at $(r, s) = (1, 1)$ sending $r^i s^j \mapsto 1$. -/
noncomputable def laurentEval11 : AddMonoidAlgebra ℤ (ℤ × ℤ) →ₐ[ℤ] ℤ :=
  AddMonoidAlgebra.lift ℤ ℤ (ℤ × ℤ) 1

/-- Evaluation of `laurentEval11` on a monomial $r^i s^j$. -/
@[simp, grind =] theorem laurentEval11_laurentMonomial (i j : ℤ) :
    laurentEval11 (laurentMonomial i j) = 1 := by simp [laurentEval11, laurentMonomial_def]

/-- Formal derivative at $s = 1$, $\partial_s(\,\cdot\,)|_{s=1}$, mapping
$c\, r^i s^j \mapsto c j\, r^i$. -/
noncomputable def laurentDsAt1 : AddMonoidAlgebra ℤ (ℤ × ℤ) →+ AddMonoidAlgebra ℤ ℤ :=
  AddMonoidAlgebra.liftNC
    { toFun := AddMonoidAlgebra.single 0, map_zero' := AddMonoidAlgebra.single_zero _,
      map_add' := AddMonoidAlgebra.single_add _ }
    (fun p : Multiplicative (ℤ × ℤ) ↦
      AddMonoidAlgebra.single (Multiplicative.toAdd p).1 (Multiplicative.toAdd p).2)

/-- Evaluation of `laurentDsAt1` on a monomial $r^i s^j$. -/
@[simp, grind =] theorem laurentDsAt1_laurentMonomial (i j : ℤ) :
    laurentDsAt1 (laurentMonomial i j) = AddMonoidAlgebra.single i j := by
  simp [laurentDsAt1, laurentMonomial_def, AddMonoidAlgebra.single_mul_single]

/-- Product-rule evaluation $\partial_s (G \cdot (1 - s))|_{s=1} = -G|_{s=1}$. -/
theorem laurentDsAt1_mul_one_sub_s (G : AddMonoidAlgebra ℤ (ℤ × ℤ)) :
    laurentDsAt1 (G * (1 - laurentMonomial 0 1)) = -laurentEvalS1 G := by
  induction G using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, neg_add]
  | single p c =>
    rw [laurentMonomial_def, mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, mul_one,
      map_sub]
    dsimp only [laurentDsAt1, laurentEvalS1]
    rw [AddMonoidAlgebra.liftNC_single, AddMonoidAlgebra.liftNC_single,
      AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
    change AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single p.1 p.2 -
        AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single (p + (0, 1)).1 (p + (0, 1)).2 =
      -AddMonoidAlgebra.single p.1 c
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, zero_add, zero_add,
      Prod.fst_add, Prod.snd_add, add_zero, ← AddMonoidAlgebra.single_sub, mul_add, mul_one,
      sub_add_cancel_left, AddMonoidAlgebra.single_neg]

/-- Mixed formal derivative at $(r, s) = (1, 1)$, $\partial_r \partial_s (\,\cdot\,)|_{r=s=1}$,
mapping $c\, r^i s^j \mapsto c i j$. -/
noncomputable def laurentDrDsAt11 : AddMonoidAlgebra ℤ (ℤ × ℤ) →+ ℤ :=
  AddMonoidAlgebra.liftNC (AddMonoidHom.id ℤ)
    (fun p : Multiplicative (ℤ × ℤ) ↦ (Multiplicative.toAdd p).1 * (Multiplicative.toAdd p).2)

/-- Evaluation of `laurentDrDsAt11` on a monomial $r^i s^j$. -/
@[simp, grind =] theorem laurentDrDsAt11_laurentMonomial (i j : ℤ) :
    laurentDrDsAt11 (laurentMonomial i j) = i * j := by
  simp [laurentDrDsAt11, laurentMonomial_def]

/-- Product-rule evaluation $\partial_r \partial_s (G (1 - r)(1 - s))|_{r=s=1} = G(1, 1)$. -/
theorem laurentDrDsAt11_mul_one_sub (G : AddMonoidAlgebra ℤ (ℤ × ℤ)) :
    laurentDrDsAt11 (G * (1 - laurentMonomial 1 0) * (1 - laurentMonomial 0 1)) =
      laurentEval11 G := by
  induction G using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, add_mul, map_add, hx, hy, map_add]
  | single p c =>
    have hm11 : laurentMonomial 1 0 * laurentMonomial 0 1 = laurentMonomial 1 1 := by
      rw [← laurentMonomial_add]; simp
    have hsub : AddMonoidAlgebra.single p c * (1 - laurentMonomial 1 0) *
          (1 - laurentMonomial 0 1) =
        AddMonoidAlgebra.single p c - AddMonoidAlgebra.single p c * laurentMonomial 1 0 -
          AddMonoidAlgebra.single p c * laurentMonomial 0 1 +
          AddMonoidAlgebra.single p c * laurentMonomial 1 1 := by
      rw [← hm11]; ring
    rw [hsub, laurentMonomial_def, laurentMonomial_def, laurentMonomial_def,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, mul_one, map_add, map_sub, map_sub]
    simp only [laurentDrDsAt11, laurentEval11, AddMonoidAlgebra.liftNC_single,
      AddMonoidHom.id_apply, toAdd_ofAdd, Prod.fst_add, Prod.snd_add,
      AddMonoidAlgebra.lift_single, MonoidHom.one_apply]
    ring

end PaperLib.JackPlancherel

open YoungDiagram

namespace PaperLib.YoungDiagram

open PaperLib.JackPlancherel

/-! ### 1. Ordered Inside Corners and Sentinel Coordinates -/

section OrderedCorners

/-- A cell `c` is an inside corner of `μ` iff `c ∈ μ` and `μ.cells.erase c` is a lower set. -/
theorem isCorner_iff_mem_erase_isLowerSet (μ : YoungDiagram) (c : ℕ × ℕ) :
    μ.IsCorner c ↔ c ∈ μ ∧ IsLowerSet (μ.cells.erase c : Set (ℕ × ℕ)) := by
  refine ⟨fun hc ↦ ⟨hc.mem, fun d e hde he ↦ ?_⟩, fun ⟨hmem, hlow⟩ ↦ ?_⟩
  · rw [Finset.mem_coe, Finset.mem_erase] at he ⊢
    refine ⟨fun heq ↦ ?_, μ.isLowerSet hde he.2⟩
    subst heq
    rcases Nat.lt_or_eq_of_le hde.1 with h1 | h1
    · exact hc.below_notMem (μ.isLowerSet ⟨h1, hde.2⟩ he.2)
    · rcases Nat.lt_or_eq_of_le hde.2 with h2 | h2
      · exact hc.right_notMem (μ.isLowerSet ⟨by omega, h2⟩ he.2)
      · exact he.1 (Prod.ext h1.symm h2.symm)
  · rw [isCorner_def]
    refine ⟨hmem, fun hr ↦ ?_, fun hb ↦ ?_⟩
    · have h := hlow (show c ≤ (c.1, c.2 + 1) from ⟨le_rfl, Nat.le_succ _⟩)
        (Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨fun heq ↦ by have := congrArg Prod.snd heq; dsimp only at this; omega, hr⟩))
      rw [Finset.mem_coe, Finset.mem_erase] at h; exact h.1 rfl
    · have h := hlow (show c ≤ (c.1 + 1, c.2) from ⟨Nat.le_succ _, le_rfl⟩)
        (Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨fun heq ↦ by have := congrArg Prod.fst heq; dsimp only at this; omega, hb⟩))
      rw [Finset.mem_coe, Finset.mem_erase] at h; exact h.1 rfl

/-- Row-length jump criterion: `(i, j)` is an inside corner of `μ` iff `μ.rowLen i = j + 1` and
`μ.rowLen (i + 1) < μ.rowLen i`. -/
theorem isCorner_iff_rowLen_lt (μ : YoungDiagram) (i j : ℕ) :
    μ.IsCorner (i, j) ↔ μ.rowLen i = j + 1 ∧ μ.rowLen (i + 1) < μ.rowLen i := by
  rw [isCorner_def, mem_iff_lt_rowLen, mem_iff_lt_rowLen, mem_iff_lt_rowLen]; dsimp only; omega

/-- Column-length jump criterion: `(i, j)` is an inside corner of `μ` iff `μ.colLen j = i + 1` and
`μ.colLen (j + 1) < μ.colLen j`. -/
theorem isCorner_iff_colLen_lt (μ : YoungDiagram) (i j : ℕ) :
    μ.IsCorner (i, j) ↔ μ.colLen j = i + 1 ∧ μ.colLen (j + 1) < μ.colLen j := by
  rw [isCorner_def, mem_iff_lt_colLen, mem_iff_lt_colLen, mem_iff_lt_colLen]; dsimp only; omega

/-- Column-length jump criterion for addable cells: `(i, j)` is addable to `μ` iff
`μ.colLen j = i` and `(j = 0 ∨ i < μ.colLen (j - 1))`. -/
theorem isAddable_iff_colLen (μ : YoungDiagram) (i j : ℕ) :
    μ.IsAddable (i, j) ↔ μ.colLen j = i ∧ (j = 0 ∨ i < μ.colLen (j - 1)) := by
  rw [show (i, j) = ((j, i) : ℕ × ℕ).swap from rfl, ← isAddable_transpose,
    isAddable_iff_rowLen, rowLen_transpose, eq_comm]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun j' hj ↦ ?_⟩⟩
  · rcases j with _ | j'
    · exact Or.inl rfl
    · exact Or.inr (by simpa [rowLen_transpose] using h2 j' rfl)
  · rcases h2 with rfl | hlt
    · omega
    · simpa [hj, rowLen_transpose] using hlt

/-- Conjugating `μ` swaps the set of addable cells. -/
theorem addables_transpose (μ : YoungDiagram) :
    μ.transpose.addables = μ.addables.image Prod.swap := by
  ext ⟨i, j⟩
  rw [mem_addables, isAddable_transpose, Finset.mem_image]
  refine ⟨fun h ↦ ⟨(j, i), mem_addables.mpr h, rfl⟩, ?_⟩
  rintro ⟨⟨a, b⟩, hab, hswap⟩
  have h12 := Prod.mk.inj hswap
  have heq : ((i, j) : ℕ × ℕ).swap = (a, b) := Prod.ext h12.2.symm h12.1.symm
  rw [heq]; exact mem_addables.mp hab

/-- Two inside corners of `μ` sharing a column are equal. -/
theorem IsCorner.eq_of_snd_eq {μ : YoungDiagram} {c d : ℕ × ℕ}
    (hc : μ.IsCorner c) (hd : μ.IsCorner d) (h : c.2 = d.2) : c = d := by
  have hcc := hc.colLen_eq_fst_add_one; have hdc := hd.colLen_eq_fst_add_one
  rw [h] at hcc; exact Prod.ext (by omega) h

/-- Two inside corners of `μ` have equal column coordinates if and only if they are equal. -/
theorem IsCorner.snd_eq_iff {μ : YoungDiagram} {c d : ℕ × ℕ}
    (hc : μ.IsCorner c) (hd : μ.IsCorner d) : c.2 = d.2 ↔ c = d :=
  ⟨IsCorner.eq_of_snd_eq hc hd, congrArg Prod.snd⟩

/-- Two inside corners of `μ` have equal row coordinates if and only if they are equal. -/
theorem IsCorner.fst_eq_iff {μ : YoungDiagram} {c d : ℕ × ℕ}
    (hc : μ.IsCorner c) (hd : μ.IsCorner d) : c.1 = d.1 ↔ c = d :=
  ⟨hc.eq_of_fst_eq hd, congrArg Prod.fst⟩

/-- On inside corners of `μ`, column coordinates increase strictly iff row coordinates decrease
strictly. -/
theorem IsCorner.snd_lt_iff_fst_lt {μ : YoungDiagram} {c d : ℕ × ℕ}
    (hc : μ.IsCorner c) (hd : μ.IsCorner d) : c.2 < d.2 ↔ d.1 < c.1 :=
  ⟨fun h2 ↦ by
    by_contra hle; have := congrArg Prod.snd (hc.eq_of_le hd.mem ⟨Nat.le_of_not_lt hle, h2.le⟩)
    omega,
   fun h1 ↦ by
    by_contra hle; have := congrArg Prod.fst (hd.eq_of_le hc.mem ⟨h1.le, Nat.le_of_not_lt hle⟩)
    omega⟩

/-- The empty Young diagram `⊥` has no inside corners. -/
theorem corners_bot : (⊥ : YoungDiagram).corners = ∅ := by
  ext c; rw [mem_corners, isCorner_def]; simp

/-- Number of inside corners $|\mathcal{C}(\mu)|$ of a Young diagram `μ`. -/
def cornerCount (μ : YoungDiagram) : ℕ := μ.corners.card

/-- Defining equation for `PaperLib.YoungDiagram.cornerCount`. -/
theorem cornerCount_def (μ : YoungDiagram) : cornerCount μ = μ.corners.card := by rfl

/-- The empty Young diagram has zero inside corners. -/
@[simp, grind =] theorem cornerCount_bot : cornerCount ⊥ = 0 := by
  rw [cornerCount_def, corners_bot, Finset.card_empty]

/-- A Young diagram has inside corners if and only if it has at least one cell. -/
theorem cornerCount_pos_iff {μ : YoungDiagram} : 0 < cornerCount μ ↔ 0 < μ.card :=
  Finset.card_pos.trans ⟨fun ⟨_, hc⟩ ↦ (mem_corners.mp hc).card_pos, μ.corners_nonempty⟩

/-- A Young diagram has zero inside corners if and only if it is empty. -/
@[simp, grind =] theorem cornerCount_eq_zero_iff {μ : YoungDiagram} :
    cornerCount μ = 0 ↔ μ = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ cornerCount_bot⟩; by_contra hne
  have := cornerCount_pos_iff.mpr (Finset.card_pos.mpr
    (Finset.ne_empty_iff_nonempty.mp fun hemp ↦ hne (YoungDiagram.ext hemp))); omega

/-- Projecting `μ.corners` to column coordinates preserves cardinality `cornerCount μ`. -/
theorem card_image_snd_corners (μ : YoungDiagram) :
    (μ.corners.image Prod.snd).card = cornerCount μ :=
  Finset.card_image_of_injOn fun _ hc _ hd h ↦
    IsCorner.eq_of_snd_eq (mem_corners.mp hc) (mem_corners.mp hd) h

/-- Canonical enumeration of `μ.corners` from bottom-left to top-right, strictly increasing in `.2`
and strictly decreasing in `.1`. -/
noncomputable def orderedCorner (μ : YoungDiagram) : Fin (cornerCount μ) ↪ (ℕ × ℕ) where
  toFun i :=
    let j := (μ.corners.image Prod.snd).orderEmbOfFin (card_image_snd_corners μ) i
    (μ.colLen j - 1, j)
  inj' _ _ h := ((μ.corners.image Prod.snd).orderEmbOfFin (card_image_snd_corners μ)).injective
    (congrArg Prod.snd h)

/-- Defining formula for `PaperLib.YoungDiagram.orderedCorner`. -/
theorem orderedCorner_def (μ : YoungDiagram) (i : Fin (cornerCount μ)) :
    orderedCorner μ i =
      (μ.colLen ((μ.corners.image Prod.snd).orderEmbOfFin (card_image_snd_corners μ) i) - 1,
        (μ.corners.image Prod.snd).orderEmbOfFin (card_image_snd_corners μ) i) := by rfl

/-- Every cell enumerated by `PaperLib.YoungDiagram.orderedCorner` is an inside corner of `μ`. -/
@[simp] theorem isCorner_orderedCorner (μ : YoungDiagram) (i : Fin (cornerCount μ)) :
    μ.IsCorner (orderedCorner μ i) := by
  obtain ⟨c, hc, hcj⟩ := Finset.mem_image.mp
    (Finset.orderEmbOfFin_mem _ (card_image_snd_corners μ) i)
  have hcorner := mem_corners.mp hc
  have heq : orderedCorner μ i = c := Prod.ext (by
    rw [orderedCorner_def]; dsimp only; rw [← hcj, hcorner.colLen_eq_fst_add_one]; omega) hcj.symm
  exact heq ▸ hcorner

/-- Every cell enumerated by `PaperLib.YoungDiagram.orderedCorner` belongs to `μ.corners`. -/
theorem orderedCorner_mem_corners (μ : YoungDiagram) (i : Fin (cornerCount μ)) :
    orderedCorner μ i ∈ μ.corners := mem_corners.mpr (isCorner_orderedCorner μ i)

/-- Column coordinates of `PaperLib.YoungDiagram.orderedCorner` are strictly increasing. -/
theorem strictMono_snd_orderedCorner (μ : YoungDiagram) :
    StrictMono (fun i : Fin (cornerCount μ) ↦ (orderedCorner μ i).2) := fun _ _ hij ↦
  ((μ.corners.image Prod.snd).orderEmbOfFin (card_image_snd_corners μ)).strictMono hij

/-- Row coordinates of `PaperLib.YoungDiagram.orderedCorner` are strictly decreasing. -/
theorem strictAnti_fst_orderedCorner (μ : YoungDiagram) :
    StrictAnti (fun i : Fin (cornerCount μ) ↦ (orderedCorner μ i).1) :=
  fun i j hij ↦
    (IsCorner.snd_lt_iff_fst_lt (isCorner_orderedCorner μ i) (isCorner_orderedCorner μ j)).mp
    (strictMono_snd_orderedCorner μ hij)

/-- Column comparison for `PaperLib.YoungDiagram.orderedCorner`. -/
@[simp, grind =] theorem snd_orderedCorner_lt_iff {μ : YoungDiagram} {i j : Fin (cornerCount μ)} :
    (orderedCorner μ i).2 < (orderedCorner μ j).2 ↔ i < j :=
  (strictMono_snd_orderedCorner μ).lt_iff_lt

/-- Row comparison for `PaperLib.YoungDiagram.orderedCorner`. -/
@[simp, grind =] theorem fst_orderedCorner_lt_iff {μ : YoungDiagram} {i j : Fin (cornerCount μ)} :
    (orderedCorner μ i).1 < (orderedCorner μ j).1 ↔ j < i :=
  (strictAnti_fst_orderedCorner μ).lt_iff_gt

/-- A cell belongs to `μ.corners` if and only if it appears in
`PaperLib.YoungDiagram.orderedCorner`. -/
theorem mem_corners_iff_exists_orderedCorner {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ μ.corners ↔ ∃ i : Fin (cornerCount μ), orderedCorner μ i = c := by
  refine ⟨fun hc ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ orderedCorner_mem_corners μ i⟩
  obtain ⟨i, hi⟩ : c.2 ∈ Set.range
      ((μ.corners.image Prod.snd).orderEmbOfFin (card_image_snd_corners μ)) := by
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem Prod.snd hc
  exact ⟨i, IsCorner.eq_of_snd_eq (isCorner_orderedCorner μ i) (mem_corners.mp hc)
    (by simpa [orderedCorner_def] using hi)⟩

/-- Uniqueness of the bottom-left-to-top-right corner enumeration: any map
`Fin (cornerCount μ) → ℕ × ℕ` into `μ.corners` with strictly decreasing row coordinates coincides
with `PaperLib.YoungDiagram.orderedCorner μ`. -/
theorem orderedCorner_unique_of_strictAnti {μ : YoungDiagram}
    (f : Fin (cornerCount μ) → ℕ × ℕ) (hf_mem : ∀ i, f i ∈ μ.corners)
    (hf_anti : StrictAnti fun i ↦ (f i).1) : f = orderedCorner μ := by
  have hsnd : (fun i ↦ (f i).2) =
      ⇑((μ.corners.image Prod.snd).orderEmbOfFin (card_image_snd_corners μ)) :=
    Finset.orderEmbOfFin_unique (card_image_snd_corners μ)
      (fun i ↦ Finset.mem_image_of_mem Prod.snd (hf_mem i))
      (fun _ _ hij ↦ (IsCorner.snd_lt_iff_fst_lt (mem_corners.mp (hf_mem _))
        (mem_corners.mp (hf_mem _))).mpr (hf_anti hij))
  exact funext fun i ↦ IsCorner.eq_of_snd_eq (mem_corners.mp (hf_mem i))
    (isCorner_orderedCorner μ i) (congrFun hsnd i)

/-- Bijection between `Fin (cornerCount μ)` and `μ.corners` induced by
`PaperLib.YoungDiagram.orderedCorner`. -/
noncomputable def orderedCornerEquiv (μ : YoungDiagram) : Fin (cornerCount μ) ≃ μ.corners :=
  Equiv.ofBijective (fun i ↦ ⟨orderedCorner μ i, orderedCorner_mem_corners μ i⟩)
    ⟨fun _ _ h ↦ (orderedCorner μ).injective (congrArg Subtype.val h),
      fun ⟨_, hc⟩ ↦ let ⟨i, hi⟩ := mem_corners_iff_exists_orderedCorner.mp hc; ⟨i, Subtype.ext hi⟩⟩

/-- Defining equation for `PaperLib.YoungDiagram.orderedCornerEquiv`. -/
theorem orderedCornerEquiv_def (μ : YoungDiagram) :
    orderedCornerEquiv μ =
      Equiv.ofBijective (fun i ↦ ⟨orderedCorner μ i, orderedCorner_mem_corners μ i⟩)
        ⟨fun _ _ h ↦ (orderedCorner μ).injective (congrArg Subtype.val h),
          fun ⟨_, hc⟩ ↦
            let ⟨i, hi⟩ := mem_corners_iff_exists_orderedCorner.mp hc; ⟨i, Subtype.ext hi⟩⟩ := by
  rfl

/-- Underlying cell of `orderedCornerEquiv μ i`. -/
@[simp, grind =] theorem coe_orderedCornerEquiv_apply (μ : YoungDiagram) (i : Fin (cornerCount μ)) :
    ((orderedCornerEquiv μ i : μ.corners) : ℕ × ℕ) = orderedCorner μ i := by rfl

/-- `orderedCorner` evaluated at `(orderedCornerEquiv μ).symm c` recovers `c`. -/
@[simp, grind =] theorem orderedCorner_orderedCornerEquiv_symm (μ : YoungDiagram) (c : μ.corners) :
    orderedCorner μ ((orderedCornerEquiv μ).symm c) = c.val :=
  congrArg Subtype.val ((orderedCornerEquiv μ).apply_symm_apply c)

/-- 1-indexed integer row coordinate $\rho_k(\mu)$ for $1 \le k \le m$, and $-1$ otherwise. -/
noncomputable def cornerRowZ (μ : YoungDiagram) (k : ℕ) : ℤ :=
  if h : 1 ≤ k ∧ k ≤ cornerCount μ then ((orderedCorner μ ⟨k - 1, by omega⟩).1 : ℤ) else -1

/-- Defining equation for `PaperLib.YoungDiagram.cornerRowZ`. -/
theorem cornerRowZ_def (μ : YoungDiagram) (k : ℕ) : cornerRowZ μ k =
    if h : 1 ≤ k ∧ k ≤ cornerCount μ then ((orderedCorner μ ⟨k - 1, by omega⟩).1 : ℤ)
    else -1 := by rfl

/-- 1-indexed integer column coordinate $\gamma_k(\mu)$ for $1 \le k \le m$, and $-1$ otherwise. -/
noncomputable def cornerColZ (μ : YoungDiagram) (k : ℕ) : ℤ :=
  if h : 1 ≤ k ∧ k ≤ cornerCount μ then ((orderedCorner μ ⟨k - 1, by omega⟩).2 : ℤ) else -1

/-- Defining equation for `PaperLib.YoungDiagram.cornerColZ`. -/
theorem cornerColZ_def (μ : YoungDiagram) (k : ℕ) : cornerColZ μ k =
    if h : 1 ≤ k ∧ k ≤ cornerCount μ then ((orderedCorner μ ⟨k - 1, by omega⟩).2 : ℤ)
    else -1 := by rfl

/-- Evaluation of `PaperLib.YoungDiagram.cornerRowZ` on `1 ≤ k ≤ cornerCount μ`. -/
theorem cornerRowZ_of_le {μ : YoungDiagram} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ cornerCount μ) :
    cornerRowZ μ k = ((orderedCorner μ ⟨k - 1, by omega⟩).1 : ℤ) := dite_eq_left ⟨hk1, hk2⟩

/-- Evaluation of `PaperLib.YoungDiagram.cornerColZ` on `1 ≤ k ≤ cornerCount μ`. -/
theorem cornerColZ_of_le {μ : YoungDiagram} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ cornerCount μ) :
    cornerColZ μ k = ((orderedCorner μ ⟨k - 1, by omega⟩).2 : ℤ) := dite_eq_left ⟨hk1, hk2⟩

/-- Sentinel row coordinate at index `0`: $\rho_0(\mu) = -1$. -/
@[simp, grind =] theorem cornerRowZ_zero (μ : YoungDiagram) : cornerRowZ μ 0 = -1 :=
  dite_eq_right (by omega)

/-- Sentinel column coordinate at index `0`: $\gamma_0(\mu) = -1$. -/
@[simp, grind =] theorem cornerColZ_zero (μ : YoungDiagram) : cornerColZ μ 0 = -1 :=
  dite_eq_right (by omega)

/-- Sentinel row coordinate above `cornerCount μ`: $\rho_k(\mu) = -1$ for $k > m$. -/
theorem cornerRowZ_of_gt {μ : YoungDiagram} {k : ℕ} (hk : cornerCount μ < k) :
    cornerRowZ μ k = -1 := dite_eq_right (by omega)

/-- Sentinel column coordinate above `cornerCount μ`: $\gamma_k(\mu) = -1$ for $k > m$. -/
theorem cornerColZ_of_gt {μ : YoungDiagram} {k : ℕ} (hk : cornerCount μ < k) :
    cornerColZ μ k = -1 := dite_eq_right (by omega)

/-- Sentinel row coordinate at `cornerCount μ + 1`: $\rho_{m+1}(\mu) = -1$. -/
@[simp, grind =] theorem cornerRowZ_succ_cornerCount (μ : YoungDiagram) :
    cornerRowZ μ (cornerCount μ + 1) = -1 := cornerRowZ_of_gt (μ := μ) (Nat.lt_succ_self _)

/-- Sentinel column coordinate at `cornerCount μ + 1`: $\gamma_{m+1}(\mu) = -1$. -/
@[simp, grind =] theorem cornerColZ_succ_cornerCount (μ : YoungDiagram) :
    cornerColZ μ (cornerCount μ + 1) = -1 := cornerColZ_of_gt (μ := μ) (Nat.lt_succ_self _)

/-- For $1 \le k \le m$, $\rho_k(\mu) \ge 0$. -/
theorem cornerRowZ_nonneg {μ : YoungDiagram} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ cornerCount μ) :
    0 ≤ cornerRowZ μ k := by rw [cornerRowZ_of_le (μ := μ) hk1 hk2]; exact Int.natCast_nonneg _

/-- For $1 \le k \le m$, $\gamma_k(\mu) \ge 0$. -/
theorem cornerColZ_nonneg {μ : YoungDiagram} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ cornerCount μ) :
    0 ≤ cornerColZ μ k := by rw [cornerColZ_of_le (μ := μ) hk1 hk2]; exact Int.natCast_nonneg _

/-- For every `k : ℕ`, $\rho_k(\mu) \ge -1$. -/
theorem cornerRowZ_ge_neg_one (μ : YoungDiagram) (k : ℕ) : -1 ≤ cornerRowZ μ k := by
  rw [cornerRowZ_def]; split_ifs <;> omega

/-- For every `k : ℕ`, $\gamma_k(\mu) \ge -1$. -/
theorem cornerColZ_ge_neg_one (μ : YoungDiagram) (k : ℕ) : -1 ≤ cornerColZ μ k := by
  rw [cornerColZ_def]; split_ifs <;> omega

/-- Strict decrease $\rho_1 > \dots > \rho_m > \rho_{m+1} = -1$ across $1 \le k_1 < k_2 \le m + 1$.
-/
theorem cornerRowZ_lt_cornerRowZ {μ : YoungDiagram} {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂) (hk₂ : k₂ ≤ cornerCount μ + 1) :
    cornerRowZ μ k₂ < cornerRowZ μ k₁ := by
  rcases Nat.lt_or_eq_of_le hk₂ with hk₂_lt | rfl
  · rw [cornerRowZ_of_le (μ := μ) (by omega) (by omega), cornerRowZ_of_le (μ := μ) hk₁ (by omega)]
    exact Int.ofNat_lt.mpr (strictAnti_fst_orderedCorner μ
      (show (⟨k₁ - 1, by omega⟩ : Fin _) < ⟨k₂ - 1, by omega⟩ by simp [Fin.lt_def]; omega))
  · rw [cornerRowZ_succ_cornerCount μ]; have := cornerRowZ_nonneg (μ := μ) hk₁ (by omega); omega

/-- Weak decrease of corner row coordinates across $1 \le k_1 \le k_2 \le m + 1$. -/
theorem cornerRowZ_le_cornerRowZ {μ : YoungDiagram} {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂) (hk₂ : k₂ ≤ cornerCount μ + 1) :
    cornerRowZ μ k₂ ≤ cornerRowZ μ k₁ :=
  hle.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (cornerRowZ_lt_cornerRowZ (μ :=
    μ) hk₁ hlt hk₂).le

/-- Strict increase $-1 = \gamma_0 < \gamma_1 < \dots < \gamma_m$ across $0 \le k_1 < k_2 \le m$. -/
theorem cornerColZ_lt_cornerColZ {μ : YoungDiagram} {k₁ k₂ : ℕ}
    (hlt : k₁ < k₂) (hk₂ : k₂ ≤ cornerCount μ) :
    cornerColZ μ k₁ < cornerColZ μ k₂ := by
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
  · rw [cornerColZ_zero μ]; have := cornerColZ_nonneg (μ := μ) (by omega) hk₂; omega
  · rw [cornerColZ_of_le (μ := μ) hk₁ (by omega), cornerColZ_of_le (μ := μ) (by omega) hk₂]
    exact Int.ofNat_lt.mpr (strictMono_snd_orderedCorner μ
      (show (⟨k₁ - 1, by omega⟩ : Fin _) < ⟨k₂ - 1, by omega⟩ by simp [Fin.lt_def]; omega))

/-- Weak increase of corner column coordinates across $0 \le k_1 \le k_2 \le m$. -/
theorem cornerColZ_le_cornerColZ {μ : YoungDiagram} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (hk₂ : k₂ ≤ cornerCount μ) :
    cornerColZ μ k₁ ≤ cornerColZ μ k₂ :=
  hle.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (cornerColZ_lt_cornerColZ (μ := μ) hlt hk₂).le

/-- For $1 \le k \le m$, casting `(cornerRowZ μ k).toNat` back to `ℤ` recovers `cornerRowZ μ k`. -/
theorem toNat_cornerRowZ_cast {μ : YoungDiagram} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ cornerCount μ) :
    ((cornerRowZ μ k).toNat : ℤ) = cornerRowZ μ k :=
  Int.toNat_of_nonneg (cornerRowZ_nonneg (μ := μ) hk1 hk2)

/-- For $1 \le k \le m$, casting `(cornerColZ μ k).toNat` back to `ℤ` recovers `cornerColZ μ k`. -/
theorem toNat_cornerColZ_cast {μ : YoungDiagram} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ cornerCount μ) :
    ((cornerColZ μ k).toNat : ℤ) = cornerColZ μ k :=
  Int.toNat_of_nonneg (cornerColZ_nonneg (μ := μ) hk1 hk2)

/-- For $1 \le k \le m$, `((cornerRowZ μ k).toNat, (cornerColZ μ k).toNat)` equals
`orderedCorner μ ⟨k - 1, _⟩`. -/
theorem mk_toNat_cornerRowZ_cornerColZ {μ : YoungDiagram} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ cornerCount μ) :
    ((cornerRowZ μ k).toNat, (cornerColZ μ k).toNat) = orderedCorner μ ⟨k - 1, by omega⟩ :=
  Prod.ext (by rw [cornerRowZ_of_le (μ := μ) hk1 hk2, Int.toNat_natCast])
    (by rw [cornerColZ_of_le (μ := μ) hk1 hk2, Int.toNat_natCast])

/-- For $1 \le k \le m$, `((cornerRowZ μ k).toNat, (cornerColZ μ k).toNat)` is an inside corner of
`μ`. -/
theorem isCorner_toNat_cornerRowZ_cornerColZ {μ : YoungDiagram} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ cornerCount μ) :
    μ.IsCorner ((cornerRowZ μ k).toNat, (cornerColZ μ k).toNat) := by
  rw [mk_toNat_cornerRowZ_cornerColZ (μ :=
    μ) hk1 hk2]; exact isCorner_orderedCorner μ ⟨k - 1, by omega⟩

/-- Reindexing a product over `μ.corners` to `Finset.Icc 1 (cornerCount μ)`. -/
@[to_additive /-- Reindexing a sum over `μ.corners` to `Finset.Icc 1 (cornerCount μ)`. -/]
theorem prod_corners_eq_prod_Icc {M : Type*} [CommMonoid M]
    (μ : YoungDiagram) (f : ℕ × ℕ → M) :
    ∏ c ∈ μ.corners, f c =
      ∏ k ∈ Finset.Icc 1 (cornerCount μ), f ((cornerRowZ μ k).toNat, (cornerColZ μ k).toNat) := by
  symm
  refine Finset.prod_bij (fun k _ ↦ ((cornerRowZ μ k).toNat, (cornerColZ μ k).toNat))
    (fun k hk ↦ mem_corners.mpr (isCorner_toNat_cornerRowZ_cornerColZ (μ := μ)
      (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2))
    (fun k₁ hk₁ k₂ hk₂ h ↦ ?_) (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨hk₁1, hk₁2⟩ := Finset.mem_Icc.mp hk₁; obtain ⟨hk₂1, hk₂2⟩ := Finset.mem_Icc.mp hk₂
    rw [mk_toNat_cornerRowZ_cornerColZ (μ := μ) hk₁1 hk₁2,
      mk_toNat_cornerRowZ_cornerColZ (μ := μ) hk₂1 hk₂2] at h
    have hinj := congrArg Fin.val ((orderedCorner μ).injective h); dsimp only at hinj; omega
  · obtain ⟨i, rfl⟩ := mem_corners_iff_exists_orderedCorner.mp hc
    exact ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      by rw [mk_toNat_cornerRowZ_cornerColZ (μ := μ) (by omega) (by omega)]; congr 1⟩

end OrderedCorners

/-! ### 2. Plateau Lemmas, Outside-Corner Bijection, and Covering Step -/

section PlateauAndInterlacing

private lemma exists_orderedCorner_ge {μ : YoungDiagram} {a : ℕ × ℕ} (ha : a ∈ μ) :
    ∃ r : Fin (cornerCount μ), a ≤ orderedCorner μ r := by
  obtain ⟨d, hdT, hmax⟩ := (μ.cells.filter fun d ↦ a ≤ d).exists_max_image (fun x ↦ x.1 + x.2)
    ⟨a, Finset.mem_filter.mpr ⟨ha, le_rfl⟩⟩
  obtain ⟨hd_mem, had⟩ := Finset.mem_filter.mp hdT
  have hd_cor : μ.IsCorner d := (isCorner_def μ d).mpr ⟨hd_mem,
    fun hr ↦ by
      have h := hmax _ (Finset.mem_filter.mpr ⟨hr, had.1, Nat.le_succ_of_le had.2⟩)
      dsimp only at h; omega,
    fun hb ↦ by
      have h := hmax _ (Finset.mem_filter.mpr ⟨hb, Nat.le_succ_of_le had.1, had.2⟩)
      dsimp only at h; omega⟩
  obtain ⟨r, rfl⟩ := mem_corners_iff_exists_orderedCorner.mp (mem_corners.mpr hd_cor)
  exact ⟨r, had⟩

/-- **Column-length plateau (`ℕ` form)**: for $1 \le k \le m$ and $\gamma_{k-1} < j \le \gamma_k$,
`μ.colLen j = (cornerRowZ μ k).toNat + 1`. -/
theorem colLen_eq_of_cornerColZ_lt_of_le {μ : YoungDiagram} {k j : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ cornerCount μ)
    (hj_gt : cornerColZ μ (k - 1) < (j : ℤ)) (hj_le : (j : ℤ) ≤ cornerColZ μ k) :
    μ.colLen j = (cornerRowZ μ k).toNat + 1 := by
  have hc_col := (isCorner_toNat_cornerRowZ_cornerColZ (μ := μ) hk1 hk2).colLen_eq_fst_add_one
  refine le_antisymm ?_ (hc_col ▸ μ.colLen_anti j _
    (by have := toNat_cornerColZ_cast (μ := μ) hk1 hk2; omega))
  by_contra hgt
  obtain ⟨r, hd1, hd2⟩ := exists_orderedCorner_ge (mem_iff_lt_colLen.mpr (Nat.lt_of_not_ge hgt))
  dsimp only at hd1 hd2; have hr_lt := r.isLt
  have hfin : (⟨r.val + 1 - 1, by omega⟩ : Fin (cornerCount μ)) = r := by ext; simp
  have hrow_lt : cornerRowZ μ k < cornerRowZ μ (r.val + 1) := by
    have := toNat_cornerRowZ_cast (μ := μ) hk1 hk2
    have hrr := cornerRowZ_of_le (μ := μ) (k :=
      r.val + 1) (by omega) (by omega); rw [hfin] at hrr; omega
  have hrk : r.val + 1 < k := by
    by_contra hge
    have := cornerRowZ_le_cornerRowZ (μ := μ) (k₁ := k) (k₂ :=
      r.val + 1) hk1 (by omega) (by omega); omega
  have := cornerColZ_le_cornerColZ (μ := μ) (show r.val + 1 ≤ k - 1 by omega) (by omega)
  have hrc := cornerColZ_of_le (μ := μ) (k :=
    r.val + 1) (by omega) (by omega); rw [hfin] at hrc; omega

/-- **Column-length plateau (`ℤ` form)**: for $1 \le k \le m$ and $\gamma_{k-1} < j \le \gamma_k$,
`(μ.colLen j : ℤ) = cornerRowZ μ k + 1`. -/
theorem natCast_colLen_eq_of_cornerColZ_lt_of_le {μ : YoungDiagram} {k j : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ cornerCount μ)
    (hj_gt : cornerColZ μ (k - 1) < (j : ℤ)) (hj_le : (j : ℤ) ≤ cornerColZ μ k) :
    (μ.colLen j : ℤ) = cornerRowZ μ k + 1 := by
  rw [colLen_eq_of_cornerColZ_lt_of_le (μ := μ) hk1 hk2 hj_gt hj_le, Nat.cast_add, Nat.cast_one,
    toNat_cornerRowZ_cast (μ := μ) hk1 hk2]

/-- **Row-length plateau (`ℕ` form)**: for $1 \le k \le m$ and $\rho_{k+1} < i \le \rho_k$,
`μ.rowLen i = (cornerColZ μ k).toNat + 1`. -/
theorem rowLen_eq_of_cornerRowZ_lt_of_le {μ : YoungDiagram} {k i : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ cornerCount μ)
    (hi_gt : cornerRowZ μ (k + 1) < (i : ℤ)) (hi_le : (i : ℤ) ≤ cornerRowZ μ k) :
    μ.rowLen i = (cornerColZ μ k).toNat + 1 := by
  have hc_row := (isCorner_toNat_cornerRowZ_cornerColZ (μ := μ) hk1 hk2).rowLen_eq_snd_add_one
  refine le_antisymm ?_ (hc_row ▸ μ.rowLen_anti i _
    (by have := toNat_cornerRowZ_cast (μ := μ) hk1 hk2; omega))
  by_contra hgt
  obtain ⟨r, hd1, hd2⟩ := exists_orderedCorner_ge (mem_iff_lt_rowLen.mpr (Nat.lt_of_not_ge hgt))
  dsimp only at hd1 hd2; have hr_lt := r.isLt
  have hfin : (⟨r.val + 1 - 1, by omega⟩ : Fin (cornerCount μ)) = r := by ext; simp
  have hcol_lt : cornerColZ μ k < cornerColZ μ (r.val + 1) := by
    have := toNat_cornerColZ_cast (μ := μ) hk1 hk2
    have hrc := cornerColZ_of_le (μ := μ) (k :=
      r.val + 1) (by omega) (by omega); rw [hfin] at hrc; omega
  have hkr : k < r.val + 1 := by
    by_contra hge
    have := cornerColZ_le_cornerColZ (μ := μ) (show r.val + 1 ≤ k by omega) hk2; omega
  have := cornerRowZ_le_cornerRowZ (μ := μ) (k₁ := k + 1) (k₂ := r.val + 1)
    (by omega) (by omega) (by omega)
  have hrr := cornerRowZ_of_le (μ := μ) (k :=
    r.val + 1) (by omega) (by omega); rw [hfin] at hrr; omega

/-- **Row-length plateau (`ℤ` form)**: for $1 \le k \le m$ and $\rho_{k+1} < i \le \rho_k$,
`(μ.rowLen i : ℤ) = cornerColZ μ k + 1`. -/
theorem natCast_rowLen_eq_of_cornerRowZ_lt_of_le {μ : YoungDiagram} {k i : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ cornerCount μ)
    (hi_gt : cornerRowZ μ (k + 1) < (i : ℤ)) (hi_le : (i : ℤ) ≤ cornerRowZ μ k) :
    (μ.rowLen i : ℤ) = cornerColZ μ k + 1 := by
  rw [rowLen_eq_of_cornerRowZ_lt_of_le (μ := μ) hk1 hk2 hi_gt hi_le, Nat.cast_add, Nat.cast_one,
    toNat_cornerColZ_cast (μ := μ) hk1 hk2]

/-- For every Young diagram `μ` (including `⊥`), `(μ.colLen 0 : ℤ) = cornerRowZ μ 1 + 1`. -/
theorem natCast_colLen_zero_eq_cornerRowZ_one_add_one (μ : YoungDiagram) :
    (μ.colLen 0 : ℤ) = cornerRowZ μ 1 + 1 := by
  rcases Nat.eq_zero_or_pos (cornerCount μ) with h0 | hpos
  · obtain rfl := cornerCount_eq_zero_iff.mp h0; simp [cornerRowZ_of_gt]
  · exact natCast_colLen_eq_of_cornerColZ_lt_of_le (μ := μ) le_rfl hpos
      (by simp) (cornerColZ_nonneg (μ := μ) le_rfl hpos)

/-- For every Young diagram `μ` (including `⊥`),
`(μ.rowLen 0 : ℤ) = cornerColZ μ (cornerCount μ) + 1`. -/
theorem natCast_rowLen_zero_eq_cornerColZ_cornerCount_add_one (μ : YoungDiagram) :
    (μ.rowLen 0 : ℤ) = cornerColZ μ (cornerCount μ) + 1 := by
  rcases Nat.eq_zero_or_pos (cornerCount μ) with h0 | hpos
  · obtain rfl := cornerCount_eq_zero_iff.mp h0; simp
  · exact natCast_rowLen_eq_of_cornerRowZ_lt_of_le (μ := μ) hpos le_rfl
      (by simp) (cornerRowZ_nonneg (μ := μ) hpos le_rfl)

/-- The $k$-th outside (addable) corner $(\rho_k + 1, \gamma_{k-1} + 1)$ of `μ` for
$1 \le k \le m + 1$. -/
noncomputable def outsideCornerAt (μ : YoungDiagram) (k : ℕ) : ℕ × ℕ :=
  ((cornerRowZ μ k + 1).toNat, (cornerColZ μ (k - 1) + 1).toNat)

/-- Defining equation for `PaperLib.YoungDiagram.outsideCornerAt`. -/
theorem outsideCornerAt_def (μ : YoungDiagram) (k : ℕ) :
    outsideCornerAt μ k = ((cornerRowZ μ k + 1).toNat, (cornerColZ μ (k - 1) + 1).toNat) := by rfl

/-- Integer cast of the row coordinate of `outsideCornerAt μ k`. -/
@[simp, grind =] theorem fst_outsideCornerAt_cast (μ : YoungDiagram) (k : ℕ) :
    ((outsideCornerAt μ k).1 : ℤ) = cornerRowZ μ k + 1 :=
  Int.toNat_of_nonneg (by have := cornerRowZ_ge_neg_one μ k; omega)

/-- Integer cast of the column coordinate of `outsideCornerAt μ k`. -/
@[simp, grind =] theorem snd_outsideCornerAt_cast (μ : YoungDiagram) (k : ℕ) :
    ((outsideCornerAt μ k).2 : ℤ) = cornerColZ μ (k - 1) + 1 :=
  Int.toNat_of_nonneg (by have := cornerColZ_ge_neg_one μ (k - 1); omega)

/-- For $1 \le k \le m + 1$, `outsideCornerAt μ k` is an addable cell of `μ`. -/
theorem isAddable_outsideCornerAt {μ : YoungDiagram} {k : ℕ}
    (hk : k ∈ Finset.Icc 1 (cornerCount μ + 1)) : μ.IsAddable (outsideCornerAt μ k) := by
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  rw [outsideCornerAt_def, isAddable_iff_rowLen]
  rcases eq_or_lt_of_le hk2 with rfl | hlt_m1
  · rw [show (cornerRowZ μ (cornerCount μ + 1) + 1).toNat = 0 by simp, Nat.add_sub_cancel]
    refine ⟨Nat.cast_injective (R := ℤ) ?_, fun _ h ↦ by omega⟩
    rw [Int.toNat_of_nonneg (by have := cornerColZ_ge_neg_one μ (cornerCount μ); omega),
      natCast_rowLen_zero_eq_cornerColZ_cornerCount_add_one μ]
  · rcases eq_or_lt_of_le hk1 with rfl | hk_ge2
    · have hcol0 : (cornerRowZ μ 1 + 1).toNat = μ.colLen 0 := Nat.cast_injective (R := ℤ) <| by
        rw [Int.toNat_of_nonneg (by have := cornerRowZ_ge_neg_one μ 1; omega),
          natCast_colLen_zero_eq_cornerRowZ_one_add_one μ]
      rw [show (cornerColZ μ (1 - 1) + 1).toNat = 0 by simp, hcol0]
      refine ⟨(rowLen_eq_zero_iff.mpr le_rfl).symm, fun i' hi' ↦ ?_⟩
      have hi'_eq : i' = (cornerRowZ μ 1).toNat := by
        have := cornerRowZ_nonneg (μ := μ) le_rfl (by omega)
        have := natCast_colLen_zero_eq_cornerRowZ_one_add_one μ; omega
      rw [hi'_eq, (isCorner_toNat_cornerRowZ_cornerColZ (μ :=
        μ) le_rfl (by omega)).rowLen_eq_snd_add_one]
      omega
    · have hk_le : k ≤ cornerCount μ := by omega
      have hrow_lt := cornerRowZ_lt_cornerRowZ (μ := μ) (k₁ := k - 1) (k₂ := k)
        (by omega) (by omega) (by omega)
      have hi_cast : ((cornerRowZ μ k + 1).toNat : ℤ) = cornerRowZ μ k + 1 :=
        Int.toNat_of_nonneg (by have := cornerRowZ_ge_neg_one μ k; omega)
      have hplat := natCast_rowLen_eq_of_cornerRowZ_lt_of_le (μ := μ) (k := k - 1)
        (i := (cornerRowZ μ k + 1).toNat) (by omega) (by omega)
        (by rw [show k - 1 + 1 = k by omega]; omega) (by omega)
      refine ⟨Nat.cast_injective (R := ℤ) ?_, fun i' hi' ↦ ?_⟩
      · rw [Int.toNat_of_nonneg (by have := cornerColZ_ge_neg_one μ (k - 1); omega), hplat]
      · have hi'_eq : i' = (cornerRowZ μ k).toNat := by
          have := cornerRowZ_nonneg (μ := μ) (by omega) hk_le; omega
        rw [hi'_eq, (isCorner_toNat_cornerRowZ_cornerColZ (μ :=
          μ) (by omega) hk_le).rowLen_eq_snd_add_one]
        have := cornerColZ_lt_cornerColZ (μ := μ) (k₁ := k - 1) (k₂ := k) (by omega) hk_le
        have := toNat_cornerColZ_cast (μ := μ) (k := k - 1) (by omega) (by omega)
        have := toNat_cornerColZ_cast (μ := μ) (by omega) hk_le; omega

/-- For $1 \le k \le m + 1$, `outsideCornerAt μ k ∈ μ.addables`. -/
theorem outsideCornerAt_mem_addables {μ : YoungDiagram} {k : ℕ}
    (hk : k ∈ Finset.Icc 1 (cornerCount μ + 1)) :
    outsideCornerAt μ k ∈ μ.addables := mem_addables.mpr (isAddable_outsideCornerAt (μ := μ) hk)

/-- `outsideCornerAt μ` is injective on `Finset.Icc 1 (cornerCount μ + 1)`. -/
theorem injOn_outsideCornerAt (μ : YoungDiagram) :
    Set.InjOn (outsideCornerAt μ) (Finset.Icc 1 (cornerCount μ + 1) : Set ℕ) := by
  intro k₁ hk₁ k₂ hk₂ heq
  obtain ⟨hk₁1, hk₁2⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hk₁)
  obtain ⟨hk₂1, hk₂2⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hk₂)
  have hfst := congrArg (fun p : ℕ × ℕ ↦ (p.1 : ℤ)) heq
  rw [fst_outsideCornerAt_cast μ, fst_outsideCornerAt_cast μ] at hfst
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have := cornerRowZ_lt_cornerRowZ (μ := μ) hk₁1 hlt hk₂2; omega
  · rfl
  · have := cornerRowZ_lt_cornerRowZ (μ := μ) hk₂1 hgt hk₁2; omega

/-- **Outside-corner interlacing bijection**: `outsideCornerAt μ` maps
`Finset.Icc 1 (cornerCount μ + 1)` onto `μ.addables`. -/
@[simp, grind =] theorem image_outsideCornerAt_Icc (μ : YoungDiagram) :
    (Finset.Icc 1 (cornerCount μ + 1)).image (outsideCornerAt μ) = μ.addables := by
  ext ⟨i, j⟩; rw [Finset.mem_image, mem_addables]
  refine ⟨fun ⟨k, hk, heq⟩ ↦ heq ▸ isAddable_outsideCornerAt (μ := μ) hk, fun ha ↦ ?_⟩
  obtain ⟨hj_eq, hprev⟩ := isAddable_iff_rowLen.mp ha
  rcases i with _ | i'
  · refine ⟨cornerCount μ + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
      Prod.ext (by simp [outsideCornerAt_def]) (Nat.cast_injective (R := ℤ) ?_)⟩
    rw [snd_outsideCornerAt_cast μ, Nat.add_sub_cancel]; dsimp only
    rw [hj_eq, natCast_rowLen_zero_eq_cornerColZ_cornerCount_add_one μ]
  · have hlt : j < μ.rowLen i' := hprev i' rfl
    have hc : μ.IsCorner (i', μ.rowLen i' - 1) :=
      (isCorner_def _ _).mpr ⟨mem_iff_lt_rowLen.mpr (by omega),
        by rw [mem_iff_lt_rowLen]; dsimp only; omega,
        by rw [mem_iff_lt_rowLen]; dsimp only; omega⟩
    obtain ⟨r, hr⟩ := mem_corners_iff_exists_orderedCorner.mp (mem_corners.mpr hc)
    have hr_lt := r.isLt
    have hmem_k : r.val + 1 ∈ Finset.Icc 1 (cornerCount μ + 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine ⟨r.val + 1, hmem_k, (isAddable_outsideCornerAt (μ := μ) hmem_k).eq_of_fst_eq ha
      (Nat.cast_injective (R := ℤ) ?_)⟩
    rw [fst_outsideCornerAt_cast μ, cornerRowZ_of_le (μ := μ) (by omega) (by omega),
      show (⟨r.val + 1 - 1, by omega⟩ : Fin (cornerCount μ)) = r by ext; simp, congrArg Prod.fst hr]
    dsimp only; push_cast; rfl

/-- Every Young diagram `μ` has `cornerCount μ + 1` outside (addable) corners. -/
theorem card_addables_eq_cornerCount_add_one (μ : YoungDiagram) :
    μ.addables.card = cornerCount μ + 1 := by
  rw [← image_outsideCornerAt_Icc μ, Finset.card_image_of_injOn (injOn_outsideCornerAt μ),
    Nat.card_Icc]; omega

/-- Reindexing a product over `μ.addables` to `Finset.Icc 1 (cornerCount μ + 1)`. -/
@[to_additive /-- Reindexing a sum over `μ.addables` to `Finset.Icc 1 (cornerCount μ + 1)`. -/]
theorem prod_addables_eq_prod_Icc {M : Type*} [CommMonoid M]
    (μ : YoungDiagram) (f : ℕ × ℕ → M) :
    ∏ c ∈ μ.addables, f c = ∏ k ∈ Finset.Icc 1 (cornerCount μ + 1), f (outsideCornerAt μ k) := by
  rw [← image_outsideCornerAt_Icc μ, Finset.prod_image (injOn_outsideCornerAt μ)]

/-- Cell removed in a single-box covering step `μ ≤ lam` with `μ.card + 1 = lam.card`. -/
def removedCornerCell (μ lam : YoungDiagram) : ℕ × ℕ := (lam.cells \ μ.cells).sup id

/-- Defining equation for `PaperLib.YoungDiagram.removedCornerCell`. -/
theorem removedCornerCell_def (μ lam : YoungDiagram) :
    removedCornerCell μ lam = (lam.cells \ μ.cells).sup id := by rfl

/-- 1-indexed inside-corner position $\ell \in \{1, \dots, \mathrm{cornerCount}(\lambda)\}$ of
`removedCornerCell μ lam` in `lam` (`0` when `removedCornerCell μ lam ∉ lam.corners`). -/
noncomputable def removedCornerIdx (μ lam : YoungDiagram) : ℕ :=
  if h : removedCornerCell μ lam ∈ lam.corners then
    ((orderedCornerEquiv lam).symm ⟨removedCornerCell μ lam, h⟩ : ℕ) + 1
  else 0

/-- Defining equation for `PaperLib.YoungDiagram.removedCornerIdx`. -/
theorem removedCornerIdx_def (μ lam : YoungDiagram) :
    removedCornerIdx μ lam =
      if h : removedCornerCell μ lam ∈ lam.corners then
        ((orderedCornerEquiv lam).symm ⟨removedCornerCell μ lam, h⟩ : ℕ) + 1
      else 0 := by rfl

private lemma sdiff_cells_eq_singleton_removedCornerCell {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    lam.cells \ μ.cells = {removedCornerCell μ lam} := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_sdiff_of_subset hle]; change lam.card - μ.card = 1; omega)
  rw [removedCornerCell_def, hc, Finset.sup_singleton, id_eq]

/-- Under `μ.card + 1 = lam.card` and `μ ≤ lam`, `removedCornerCell μ lam ∉ μ`. -/
theorem notMem_removedCornerCell {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) : removedCornerCell μ lam ∉ μ :=
  (Finset.mem_sdiff.mp <| (sdiff_cells_eq_singleton_removedCornerCell hcard hle) ▸
    Finset.mem_singleton_self _).2

/-- Under `μ.card + 1 = lam.card` and `μ ≤ lam`, adjoining `removedCornerCell μ lam` to `μ.cells`
recovers `lam.cells`. -/
theorem cells_eq_insert_removedCornerCell {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    lam.cells = insert (removedCornerCell μ lam) μ.cells := by
  have hs := sdiff_cells_eq_singleton_removedCornerCell hcard hle
  ext d; rw [Finset.mem_insert]
  refine ⟨fun hd ↦ ?_, fun hd ↦ hd.elim (fun heq ↦ heq ▸ (Finset.mem_sdiff.mp
    (hs ▸ Finset.mem_singleton_self _)).1) fun hdμ ↦ hle hdμ⟩
  by_cases hdμ : d ∈ μ.cells
  · exact Or.inr hdμ
  · exact Or.inl (Finset.mem_singleton.mp (hs ▸ Finset.mem_sdiff.mpr ⟨hd, hdμ⟩))

/-- Under `μ.card + 1 = lam.card` and `μ ≤ lam`, `removedCornerCell μ lam` is an inside corner of
`lam`. -/
theorem isCorner_removedCornerCell {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) : lam.IsCorner (removedCornerCell μ lam) := by
  have hins := cells_eq_insert_removedCornerCell hcard hle
  have hnot := notMem_removedCornerCell hcard hle
  refine (isCorner_def _ _).mpr
    ⟨by rw [← mem_cells, hins]; exact Finset.mem_insert_self _ _, fun hr ↦ ?_, fun hb ↦ ?_⟩
  · rw [← mem_cells, hins, Finset.mem_insert] at hr
    exact hr.elim (fun heq ↦ by have := congrArg Prod.snd heq; dsimp only at this; omega)
      fun hrμ ↦ hnot (μ.up_left_mem le_rfl (Nat.le_succ _) hrμ)
  · rw [← mem_cells, hins, Finset.mem_insert] at hb
    exact hb.elim (fun heq ↦ by have := congrArg Prod.fst heq; dsimp only at this; omega)
      fun hbμ ↦ hnot (μ.up_left_mem (Nat.le_succ _) le_rfl hbμ)

/-- Under `μ.card + 1 = lam.card` and `μ ≤ lam`, `removedCornerCell μ lam` is addable to `μ`. -/
theorem isAddable_removedCornerCell {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    μ.IsAddable (removedCornerCell μ lam) :=
  isAddable_iff_isLowerSet.mpr ⟨notMem_removedCornerCell hcard hle, by
    rw [← Finset.coe_insert, ← cells_eq_insert_removedCornerCell hcard hle]; exact lam.isLowerSet⟩

/-- Under `μ.card + 1 = lam.card` and `μ ≤ lam`, erasing `removedCornerCell μ lam` from `lam`
recovers `μ`. -/
theorem erase_removedCornerCell {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) : lam.erase (removedCornerCell μ lam) = μ :=
  YoungDiagram.ext <| by
    rw [(isCorner_removedCornerCell hcard hle).cells_erase,
      cells_eq_insert_removedCornerCell hcard hle,
      Finset.erase_insert (notMem_removedCornerCell hcard hle)]

/-- Under `μ.card + 1 = lam.card` and `μ ≤ lam`, `removedCornerIdx μ lam` lies in
`Finset.Icc 1 (cornerCount lam)`. -/
theorem removedCornerIdx_mem_Icc {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    removedCornerIdx μ lam ∈ Finset.Icc 1 (cornerCount lam) := by
  have hmem := mem_corners.mpr (isCorner_removedCornerCell hcard hle)
  rw [removedCornerIdx_def, dite_eq_left hmem, Finset.mem_Icc]
  have := ((orderedCornerEquiv lam).symm ⟨removedCornerCell μ lam, hmem⟩).isLt; omega

/-- Under `μ.card + 1 = lam.card` and `μ ≤ lam`, `removedCornerCell μ lam` equals the ordered
inside corner of `lam` at `removedCornerIdx μ lam`. -/
theorem removedCornerCell_eq {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    removedCornerCell μ lam =
      ((cornerRowZ lam (removedCornerIdx μ lam)).toNat,
        (cornerColZ lam (removedCornerIdx μ lam)).toNat) := by
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp (removedCornerIdx_mem_Icc hcard hle)
  have hmem := mem_corners.mpr (isCorner_removedCornerCell hcard hle)
  have hval : removedCornerIdx μ lam =
      ((orderedCornerEquiv lam).symm ⟨removedCornerCell μ lam, hmem⟩ : ℕ) + 1 :=
    dite_eq_left hmem
  rw [mk_toNat_cornerRowZ_cornerColZ (μ := lam) hk1 hk2,
    show (⟨removedCornerIdx μ lam - 1, by omega⟩ : Fin (cornerCount lam)) =
      (orderedCornerEquiv lam).symm ⟨removedCornerCell μ lam, hmem⟩ by ext; dsimp only; omega,
    orderedCorner_orderedCornerEquiv_symm lam]

/-- Integer cast of `(removedCornerCell μ lam).1` under `μ.card + 1 = lam.card` and `μ ≤ lam`. -/
theorem fst_removedCornerCell_cast {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    ((removedCornerCell μ lam).1 : ℤ) = cornerRowZ lam (removedCornerIdx μ lam) := by
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp (removedCornerIdx_mem_Icc hcard hle)
  rw [congrArg Prod.fst (removedCornerCell_eq hcard hle), toNat_cornerRowZ_cast (μ := lam) hk1 hk2]

/-- Integer cast of `(removedCornerCell μ lam).2` under `μ.card + 1 = lam.card` and `μ ≤ lam`. -/
theorem snd_removedCornerCell_cast {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    ((removedCornerCell μ lam).2 : ℤ) = cornerColZ lam (removedCornerIdx μ lam) := by
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp (removedCornerIdx_mem_Icc hcard hle)
  rw [congrArg Prod.snd (removedCornerCell_eq hcard hle), toNat_cornerColZ_cast (μ := lam) hk1 hk2]

/-- Covering pairs in Young's lattice: `μ ≤ lam ∧ μ.card + 1 = lam.card` holds if and only if
`μ` is obtained from `lam` by erasing a unique ordered inside corner of `lam`. -/
theorem covering_pair_iff_existsUnique_erase_corner (μ lam : YoungDiagram) :
    (μ ≤ lam ∧ μ.card + 1 = lam.card) ↔
      ∃! ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ cornerCount lam ∧
        μ = lam.erase ((cornerRowZ lam ℓ).toNat, (cornerColZ lam ℓ).toNat) := by
  refine ⟨fun ⟨hle, hcard⟩ ↦ ?_, fun ⟨ℓ, ⟨h1, h2, hμ⟩, _⟩ ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (removedCornerIdx_mem_Icc hcard hle)
    refine ⟨removedCornerIdx μ lam, ⟨h1, h2, ?_⟩, fun ℓ' ⟨h1', h2', hμ'⟩ ↦ ?_⟩
    · rw [← removedCornerCell_eq hcard hle, erase_removedCornerCell hcard hle]
    · have hc' := isCorner_toNat_cornerRowZ_cornerColZ (μ := lam) h1' h2'
      have hnot : ((cornerRowZ lam ℓ').toNat, (cornerColZ lam ℓ').toNat) ∉ μ.cells := by
        rw [hμ', hc'.cells_erase]; exact Finset.notMem_erase _ _
      have heq : ((cornerRowZ lam ℓ').toNat, (cornerColZ lam ℓ').toNat) =
          ((cornerRowZ lam (removedCornerIdx μ lam)).toNat,
            (cornerColZ lam (removedCornerIdx μ lam)).toNat) := by
        rw [← removedCornerCell_eq hcard hle]
        exact Finset.mem_singleton.mp (sdiff_cells_eq_singleton_removedCornerCell hcard hle ▸
          Finset.mem_sdiff.mpr ⟨hc'.mem, hnot⟩)
      rw [mk_toNat_cornerRowZ_cornerColZ (μ := lam) h1' h2',
        mk_toNat_cornerRowZ_cornerColZ (μ := lam) h1 h2] at heq
      have hinj := congrArg Fin.val ((orderedCorner lam).injective heq); dsimp only at hinj; omega
  · have hc := isCorner_toNat_cornerRowZ_cornerColZ (μ := lam) h1 h2
    have hcells : μ.cells = lam.cells.erase ((cornerRowZ lam ℓ).toNat, (cornerColZ lam ℓ).toNat) :=
      hμ ▸ hc.cells_erase
    refine ⟨show μ.cells ⊆ lam.cells from hcells ▸ Finset.erase_subset _ _, ?_⟩
    change μ.cells.card + 1 = lam.cells.card
    rw [hcells]; exact Finset.card_erase_add_one hc.mem

end PlateauAndInterlacing

/-! ### 3. 2D Box and Corner Laurent Polynomials -/

section LaurentPolynomials

/-- 2D box generating Laurent polynomial $Q(\mu) = \sum_{(i, j) \in \mu} r^i s^j$. -/
noncomputable def boxPoly (μ : YoungDiagram) : AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  ∑ c ∈ μ.cells, laurentMonomial (c.1 : ℤ) (c.2 : ℤ)

/-- Defining equation for `PaperLib.YoungDiagram.boxPoly`. -/
theorem boxPoly_def (μ : YoungDiagram) :
    boxPoly μ = ∑ c ∈ μ.cells, laurentMonomial (c.1 : ℤ) (c.2 : ℤ) := by rfl

/-- `boxPoly` of the empty Young diagram is `0`. -/
@[simp, grind =] theorem boxPoly_bot : boxPoly ⊥ = 0 := by simp [boxPoly_def]

/-- Dual 2D box generating Laurent polynomial
$\overline{Q}(\mu) = \sum_{(i, j) \in \mu} r^{-i} s^{-j}$. -/
noncomputable def dualBoxPoly (μ : YoungDiagram) : AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  ∑ c ∈ μ.cells, laurentMonomial (-(c.1 : ℤ)) (-(c.2 : ℤ))

/-- Defining equation for `PaperLib.YoungDiagram.dualBoxPoly`. -/
theorem dualBoxPoly_def (μ : YoungDiagram) :
    dualBoxPoly μ = ∑ c ∈ μ.cells, laurentMonomial (-(c.1 : ℤ)) (-(c.2 : ℤ)) := by rfl

/-- `dualBoxPoly` of the empty Young diagram is `0`. -/
@[simp, grind =] theorem dualBoxPoly_bot : dualBoxPoly ⊥ = 0 := by simp [dualBoxPoly_def]

/-- Corner Laurent polynomial $C(\mu) = Q(\mu)(1 - r)(1 - s)$. -/
noncomputable def cornerPoly (μ : YoungDiagram) : AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  boxPoly μ * (1 - laurentMonomial 1 0) * (1 - laurentMonomial 0 1)

/-- Defining equation for `PaperLib.YoungDiagram.cornerPoly`. -/
theorem cornerPoly_def (μ : YoungDiagram) :
    cornerPoly μ = boxPoly μ * (1 - laurentMonomial 1 0) * (1 - laurentMonomial 0 1) := by rfl

/-- `cornerPoly` of the empty Young diagram is `0`. -/
@[simp, grind =] theorem cornerPoly_bot : cornerPoly ⊥ = 0 := by simp [cornerPoly_def]

/-- Dual corner Laurent polynomial $\overline{C}(\mu) = \overline{Q}(\mu)(1 - r^{-1})(1 - s^{-1})$.
-/
noncomputable def dualCornerPoly (μ : YoungDiagram) : AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  dualBoxPoly μ * (1 - laurentMonomial (-1) 0) * (1 - laurentMonomial 0 (-1))

/-- Defining equation for `PaperLib.YoungDiagram.dualCornerPoly`. -/
theorem dualCornerPoly_def (μ : YoungDiagram) :
    dualCornerPoly μ =
      dualBoxPoly μ * (1 - laurentMonomial (-1) 0) * (1 - laurentMonomial 0 (-1)) := by rfl

/-- `dualCornerPoly` of the empty Young diagram is `0`. -/
@[simp, grind =] theorem dualCornerPoly_bot : dualCornerPoly ⊥ = 0 := by simp [dualCornerPoly_def]

/-- Single-box covering increment $Q(\lambda) = Q(\mu) + r^{\rho_\ell} s^{\gamma_\ell}$. -/
theorem boxPoly_eq_add_removedCornerCell {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    boxPoly lam = boxPoly μ +
      laurentMonomial (cornerRowZ lam (removedCornerIdx μ lam))
        (cornerColZ lam (removedCornerIdx μ lam)) := by
  rw [boxPoly_def, boxPoly_def, cells_eq_insert_removedCornerCell hcard hle,
    Finset.sum_insert (notMem_removedCornerCell hcard hle),
    fst_removedCornerCell_cast hcard hle, snd_removedCornerCell_cast hcard hle, add_comm]

/-- Single-box covering increment
$\overline{Q}(\lambda) = \overline{Q}(\mu) + r^{-\rho_\ell} s^{-\gamma_\ell}$. -/
theorem dualBoxPoly_eq_add_removedCornerCell {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    dualBoxPoly lam = dualBoxPoly μ +
      laurentMonomial (-cornerRowZ lam (removedCornerIdx μ lam))
        (-cornerColZ lam (removedCornerIdx μ lam)) := by
  rw [dualBoxPoly_def, dualBoxPoly_def, cells_eq_insert_removedCornerCell hcard hle,
    Finset.sum_insert (notMem_removedCornerCell hcard hle),
    fst_removedCornerCell_cast hcard hle, snd_removedCornerCell_cast hcard hle, add_comm]

/-- Rewriting $\overline{C}(\mu) = \overline{Q}(\mu)(1 - r)(1 - s) r^{-1} s^{-1}$. -/
theorem dualCornerPoly_eq_mul_inv (μ : YoungDiagram) :
    dualCornerPoly μ =
      dualBoxPoly μ * (1 - laurentMonomial 1 0) * (1 - laurentMonomial 0 1) *
        laurentMonomial (-1) (-1) := by
  have hm11 : laurentMonomial (-1) (-1) = laurentMonomial (-1) 0 * laurentMonomial 0 (-1) := by
    simpa using laurentMonomial_add (-1) 0 0 (-1)
  have hr : laurentMonomial 1 0 * laurentMonomial (-1) 0 = 1 := by
    rw [← laurentMonomial_add]; simp
  have hs : laurentMonomial 0 1 * laurentMonomial 0 (-1) = 1 := by
    rw [← laurentMonomial_add]; simp
  rw [dualCornerPoly_def, hm11]
  linear_combination
    -dualBoxPoly μ * (1 - laurentMonomial 0 (-1)) * hr +
      dualBoxPoly μ * (1 - laurentMonomial 1 0) * laurentMonomial (-1) 0 * hs

/-- Applying `laurentInvolution` to `boxPoly μ` yields `dualBoxPoly μ`. -/
theorem laurentInvolution_boxPoly (μ : YoungDiagram) :
    laurentInvolution (boxPoly μ) = dualBoxPoly μ := by
  simp [boxPoly_def, dualBoxPoly_def, map_sum]

/-- Applying `laurentInvolution` to `cornerPoly μ` yields `dualCornerPoly μ`. -/
theorem laurentInvolution_cornerPoly (μ : YoungDiagram) :
    laurentInvolution (cornerPoly μ) = dualCornerPoly μ := by
  simp [cornerPoly_def, dualCornerPoly_def, laurentInvolution_boxPoly]

/-- Coefficient evaluation of `boxPoly μ` at `(a, b) : ℤ × ℤ`. -/
@[simp, grind =] theorem coeff_boxPoly (μ : YoungDiagram) (a b : ℤ) :
    (boxPoly μ).coeff (a, b) = if 0 ≤ a ∧ 0 ≤ b ∧ (a.toNat, b.toNat) ∈ μ then 1 else 0 := by
  rw [boxPoly_def, AddMonoidAlgebra.coeff_sum, sum_apply]
  simp only [coeff_laurentMonomial]
  split_ifs with h
  · obtain ⟨ha, hb, hmem⟩ := h
    rw [Finset.sum_eq_single (a.toNat, b.toNat)]
    · exact ite_eq_left (Prod.ext (by omega) (by omega))
    · exact fun c _ hne ↦ ite_eq_right fun heq ↦ hne
        (Prod.ext (by have := (Prod.mk.inj heq).1; omega) (by have := (Prod.mk.inj heq).2; omega))
    · exact fun hnot ↦ absurd hmem hnot
  · refine Finset.sum_eq_zero fun c hc ↦ ite_eq_right fun heq ↦ h ?_
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq; refine ⟨by omega, by omega, ?_⟩
    rw [show a.toNat = c.1 by omega, show b.toNat = c.2 by omega]; exact hc

/-- Local $2 \times 2$ discrete-difference formula for the coefficient of $r^a s^b$ in
`cornerPoly μ`. -/
theorem coeff_cornerPoly (μ : YoungDiagram) (a b : ℤ) :
    (cornerPoly μ).coeff (a, b) =
      (boxPoly μ).coeff (a, b) - (boxPoly μ).coeff (a - 1, b) -
        (boxPoly μ).coeff (a, b - 1) + (boxPoly μ).coeff (a - 1, b - 1) := by
  have h11 : laurentMonomial 1 0 * laurentMonomial 0 1 = laurentMonomial 1 1 := by
    rw [← laurentMonomial_add]; simp
  have halg : cornerPoly μ =
      boxPoly μ - laurentMonomial 1 0 * boxPoly μ -
        laurentMonomial 0 1 * boxPoly μ + laurentMonomial 1 1 * boxPoly μ := by
    rw [cornerPoly_def, ← h11]; ring
  have hshift : ∀ di dj : ℤ,
      (laurentMonomial di dj * boxPoly μ).coeff (a, b) = (boxPoly μ).coeff (a - di, b - dj) := by
    intro di dj
    rw [laurentMonomial_def, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, Prod.neg_mk,
      Prod.mk_add_mk, show -di + a = a - di by ring, show -dj + b = b - dj by ring]
  rw [halg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_sub,
    add_apply, sub_apply, sub_apply, hshift 1 0, hshift 0 1, hshift 1 1,
    sub_zero, sub_zero]

/-- Every coefficient of `cornerPoly μ` belongs to `{-1, 0, 1}`. -/
theorem coeff_cornerPoly_mem (μ : YoungDiagram) (a b : ℤ) :
    (cornerPoly μ).coeff (a, b) ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [coeff_cornerPoly]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have h01 : ∀ x y : ℤ, (boxPoly μ).coeff (x, y) = 0 ∨ (boxPoly μ).coeff (x, y) = 1 := fun x y ↦ by
    rw [coeff_boxPoly]; split_ifs <;> simp
  have h1_iff : ∀ x y : ℤ, (boxPoly μ).coeff (x, y) = 1 ↔
      0 ≤ x ∧ 0 ≤ y ∧ (x.toNat, y.toNat) ∈ μ :=
        fun x y ↦ by rw [coeff_boxPoly]; split_ifs <;> simp [*]
  rcases h01 a b with h1 | h1 <;> rcases h01 (a - 1) b with h2 | h2 <;>
    rcases h01 a (b - 1) with h3 | h3 <;> rcases h01 (a - 1) (b - 1) with h4 | h4 <;>
    try (rw [h1, h2, h3, h4]; omega)
  · obtain ⟨ha1, _, hab⟩ := (h1_iff (a - 1) b).mp h2; obtain ⟨_, hb1, _⟩ := (h1_iff a (b - 1)).mp h3
    have := (h1_iff (a - 1) (b - 1)).mpr ⟨ha1, hb1, μ.up_left_mem le_rfl (by omega) hab⟩; omega
  · obtain ⟨_, hb, hab⟩ := (h1_iff a b).mp h1; obtain ⟨ha1, _, _⟩ := (h1_iff (a - 1) (b - 1)).mp h4
    have := (h1_iff (a - 1) b).mpr ⟨ha1, hb, μ.up_left_mem (by omega) le_rfl hab⟩; omega

private lemma sum_laurentMonomial_Ico_telescope (a b : ℕ) (hab : a ≤ b) (u d : ℤ × ℤ) :
    (∑ t ∈ Finset.Ico a b, laurentMonomial (u.1 + t * d.1) (u.2 + t * d.2)) *
        (1 - laurentMonomial d.1 d.2) =
      laurentMonomial (u.1 + a * d.1) (u.2 + a * d.2) -
        laurentMonomial (u.1 + b * d.1) (u.2 + b * d.2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a + (n + 1) = (a + n) + 1 by omega, Finset.sum_Ico_succ_top (by omega), add_mul,
      ih (by omega), mul_sub, mul_one, ← laurentMonomial_add,
      show u.1 + ((a + n : ℕ) : ℤ) * d.1 + d.1 = u.1 + ((a + n + 1 : ℕ) : ℤ) * d.1 by
        push_cast; ring,
      show u.2 + ((a + n : ℕ) : ℤ) * d.2 + d.2 = u.2 + ((a + n + 1 : ℕ) : ℤ) * d.2 by
        push_cast; ring]
    ring

private lemma sum_range_colLen_zero_eq_sum_plateaus {M : Type*} [AddCommMonoid M]
    (μ : YoungDiagram) (f : ℕ → M) :
    ∑ i ∈ Finset.range (μ.colLen 0), f i =
      ∑ k ∈ Finset.Icc 1 (cornerCount μ),
        ∑ i ∈ Finset.Ico (cornerRowZ μ (k + 1) + 1).toNat ((cornerRowZ μ k).toNat + 1), f i := by
  have hpart : Finset.range (μ.colLen 0) =
      (Finset.Icc 1 (cornerCount μ)).biUnion fun k ↦
        Finset.Ico (cornerRowZ μ (k + 1) + 1).toNat ((cornerRowZ μ k).toNat + 1) := by
    ext i; rw [Finset.mem_range, Finset.mem_biUnion]
    refine ⟨fun hi ↦ ?_, fun ⟨k, hk, hi⟩ ↦ ?_⟩
    · obtain ⟨r, hd1, _⟩ := exists_orderedCorner_ge (mem_iff_lt_colLen.mpr hi)
      obtain ⟨k, hkS, hkmax⟩ := ((Finset.Icc 1 (cornerCount μ)).filter
        fun k ↦ (i : ℤ) ≤ cornerRowZ μ k).exists_max_image id ⟨r.val + 1, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by
          rw [cornerRowZ_of_le (μ := μ) (by omega) (by omega),
            show (⟨r.val + 1 - 1, by omega⟩ : Fin (cornerCount μ)) = r by ext; simp]
          exact Int.ofNat_le.mpr hd1⟩⟩
      obtain ⟨hk_mem, hi_le⟩ := Finset.mem_filter.mp hkS
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk_mem
      have hi_gt : cornerRowZ μ (k + 1) < (i : ℤ) := by
        rcases eq_or_lt_of_le hk2 with rfl | hlt
        · rw [cornerRowZ_succ_cornerCount μ]; omega
        · by_contra hle
          have := hkmax (k + 1) (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          dsimp only [id_eq] at this; omega
      exact ⟨k, hk_mem, Finset.mem_Ico.mpr
        ⟨by have := cornerRowZ_ge_neg_one μ (k + 1); omega,
          by have := toNat_cornerRowZ_cast (μ := μ) hk1 hk2; omega⟩⟩
    · obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; obtain ⟨_, hi2⟩ := Finset.mem_Ico.mp hi
      have := toNat_cornerRowZ_cast (μ := μ) hk1 hk2
      have := cornerRowZ_le_cornerRowZ (μ := μ) (k₁ := 1) (k₂ := k) le_rfl hk1 (by omega)
      have := natCast_colLen_zero_eq_cornerRowZ_one_add_one μ; omega
  rw [hpart, Finset.sum_biUnion]
  intro k₁ hk₁ k₂ hk₂ hne
  obtain ⟨hk₁1, hk₁2⟩ := Finset.mem_Icc.mp hk₁; obtain ⟨hk₂1, hk₂2⟩ := Finset.mem_Icc.mp hk₂
  change Disjoint _ _; rw [Finset.disjoint_left]; intro i hi₁ hi₂
  obtain ⟨h1a, h1b⟩ := Finset.mem_Ico.mp hi₁; obtain ⟨h2a, h2b⟩ := Finset.mem_Ico.mp hi₂
  have := toNat_cornerRowZ_cast (μ := μ) hk₁1 hk₁2; have := toNat_cornerRowZ_cast (μ := μ) hk₂1 hk₂2
  have := cornerRowZ_ge_neg_one μ (k₁ + 1); have := cornerRowZ_ge_neg_one μ (k₂ + 1)
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have := cornerRowZ_le_cornerRowZ (μ := μ) (k₁ := k₁ + 1) (k₂ :=
    k₂) (by omega) (by omega) (by omega)
    omega
  · exact hne rfl
  · have := cornerRowZ_le_cornerRowZ (μ := μ) (k₁ := k₂ + 1) (k₂ :=
    k₁) (by omega) (by omega) (by omega)
    omega

private lemma sum_Icc_one_succ_shift {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 (m + 1), f k = f 1 + ∑ k ∈ Finset.Icc 1 m, f (k + 1) := by
  have hsplit : Finset.Icc 1 (m + 1) = insert 1 ((Finset.Icc 1 m).image (· + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    exact ⟨fun ⟨hx1, hx2⟩ ↦ hx1.eq_or_lt.elim (fun h ↦ Or.inl h.symm)
      fun _ ↦ Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩,
      fun h ↦ h.elim (fun h1 ↦ by omega) fun ⟨_, ⟨_, _⟩, _⟩ ↦ by omega⟩
  have hnot : 1 ∉ (Finset.Icc 1 m).image (· + 1) := by
    simp only [Finset.mem_image, Finset.mem_Icc]; rintro ⟨k, ⟨hk1, _⟩, hk⟩; omega
  rw [hsplit, Finset.sum_insert hnot, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]

/-- **Corner polynomial identity (1-indexed sentinel sum form)**: for every Young diagram `μ`
(including `⊥`),
$$C(\mu) = 1 + \sum_{k=1}^m r^{\rho_k + 1} s^{\gamma_k + 1}
  - \sum_{k=1}^{m+1} r^{\rho_k + 1} s^{\gamma_{k-1} + 1}.$$ -/
theorem cornerPoly_eq_sum_Icc (μ : YoungDiagram) :
    cornerPoly μ =
      1 + (∑ k ∈ Finset.Icc 1 (cornerCount μ),
          laurentMonomial (cornerRowZ μ k + 1) (cornerColZ μ k + 1)) -
        (∑ k ∈ Finset.Icc 1 (cornerCount μ + 1),
          laurentMonomial (cornerRowZ μ k + 1) (cornerColZ μ (k - 1) + 1)) := by
  have hcells : boxPoly μ =
      ∑ i ∈ Finset.range (μ.colLen 0), ∑ j ∈ Finset.Ico 0 (μ.rowLen i),
        laurentMonomial (i : ℤ) (j : ℤ) := by
    rw [boxPoly_def]
    simpa only [toAdd_prod, toAdd_ofAdd, Nat.Ico_zero_eq_range] using
      congrArg Multiplicative.toAdd
        (μ.prod_cells_eq_prod_range (M := Multiplicative (AddMonoidAlgebra ℤ (ℤ × ℤ))) le_rfl
          fun c ↦ Multiplicative.ofAdd (laurentMonomial (c.1 : ℤ) (c.2 : ℤ)))
  have h1s : boxPoly μ * (1 - laurentMonomial 0 1) =
      ∑ i ∈ Finset.range (μ.colLen 0),
        (laurentMonomial (i : ℤ) 0 - laurentMonomial (i : ℤ) (μ.rowLen i : ℤ)) := by
    rw [hcells, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simpa using sum_laurentMonomial_Ico_telescope 0 (μ.rowLen i) (Nat.zero_le _) (i, 0) (0, 1)
  rw [show cornerPoly μ = boxPoly μ * (1 - laurentMonomial 0 1) * (1 - laurentMonomial 1 0) by
    rw [cornerPoly_def]; ring, h1s, Finset.sum_sub_distrib, sub_mul]
  have hleft : (∑ i ∈ Finset.range (μ.colLen 0), laurentMonomial (i : ℤ) 0) *
      (1 - laurentMonomial 1 0) = 1 - laurentMonomial (cornerRowZ μ 1 + 1) 0 := by
    simpa [Nat.Ico_zero_eq_range, natCast_colLen_zero_eq_cornerRowZ_one_add_one μ] using
      sum_laurentMonomial_Ico_telescope 0 (μ.colLen 0) (Nat.zero_le _) (0, 0) (1, 0)
  have hright : (∑ i ∈ Finset.range (μ.colLen 0), laurentMonomial (i : ℤ) (μ.rowLen i : ℤ)) *
      (1 - laurentMonomial 1 0) =
      ∑ k ∈ Finset.Icc 1 (cornerCount μ),
        (laurentMonomial (cornerRowZ μ (k + 1) + 1) (cornerColZ μ k + 1) -
          laurentMonomial (cornerRowZ μ k + 1) (cornerColZ μ k + 1)) := by
    rw [sum_range_colLen_zero_eq_sum_plateaus μ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have h1 := cornerRowZ_ge_neg_one μ (k + 1); have h2 := toNat_cornerRowZ_cast (μ := μ) hk1 hk2
    have hcongr : ∑ i ∈ Finset.Ico (cornerRowZ μ (k + 1) + 1).toNat ((cornerRowZ μ k).toNat + 1),
        laurentMonomial (i : ℤ) (μ.rowLen i : ℤ) =
        ∑ i ∈ Finset.Ico (cornerRowZ μ (k + 1) + 1).toNat ((cornerRowZ μ k).toNat + 1),
          laurentMonomial (i : ℤ) (cornerColZ μ k + 1) :=
      Finset.sum_congr rfl fun i hi ↦ by
        obtain ⟨hia, hib⟩ := Finset.mem_Ico.mp hi
        rw [natCast_rowLen_eq_of_cornerRowZ_lt_of_le (μ := μ) hk1 hk2 (by omega) (by omega)]
    have hle_bds : (cornerRowZ μ (k + 1) + 1).toNat ≤ (cornerRowZ μ k).toNat + 1 := by
      have := cornerRowZ_lt_cornerRowZ (μ := μ) (k₁ := k) (k₂ :=
        k + 1) hk1 (by omega) (by omega); omega
    have ht := sum_laurentMonomial_Ico_telescope _ _ hle_bds (0, cornerColZ μ k + 1) (1, 0)
    simp only [zero_add, mul_one, mul_zero, add_zero] at ht
    rw [hcongr, ht, Int.toNat_of_nonneg (by omega), Nat.cast_add, Nat.cast_one, h2]
  have hshift := sum_Icc_one_succ_shift (cornerCount μ)
    (fun k ↦ laurentMonomial (cornerRowZ μ k + 1) (cornerColZ μ (k - 1) + 1))
  simp only [Nat.sub_self, cornerColZ_zero, neg_add_cancel, Nat.add_sub_cancel] at hshift
  rw [hleft, hright, Finset.sum_sub_distrib, hshift]; ring

/-- **Corner polynomial identity (corner–addable form)**: for every Young diagram `μ` (including
`⊥`),
$$C(\mu) = 1 + \sum_{c \in \mathcal{C}(\mu)} r^{c_1 + 1} s^{c_2 + 1}
  - \sum_{c \in \mathcal{A}(\mu)} r^{c_1} s^{c_2}.$$ -/
theorem cornerPoly_eq_corners_sub_addables (μ : YoungDiagram) :
    cornerPoly μ =
      1 + (∑ c ∈ μ.corners, laurentMonomial ((c.1 : ℤ) + 1) ((c.2 : ℤ) + 1)) -
        (∑ c ∈ μ.addables, laurentMonomial (c.1 : ℤ) (c.2 : ℤ)) := by
  rw [cornerPoly_eq_sum_Icc μ, sum_corners_eq_sum_Icc μ, sum_addables_eq_sum_Icc μ]
  have h1 : (∑ k ∈ Finset.Icc 1 (cornerCount μ),
      laurentMonomial (cornerRowZ μ k + 1) (cornerColZ μ k + 1)) =
      ∑ k ∈ Finset.Icc 1 (cornerCount μ),
        laurentMonomial (((cornerRowZ μ k).toNat : ℤ) + 1) (((cornerColZ μ k).toNat : ℤ) + 1) :=
    Finset.sum_congr rfl fun k hk ↦ by
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      rw [toNat_cornerRowZ_cast (μ := μ) hk1 hk2, toNat_cornerColZ_cast (μ := μ) hk1 hk2]
  have h2 : (∑ k ∈ Finset.Icc 1 (cornerCount μ + 1),
      laurentMonomial (cornerRowZ μ k + 1) (cornerColZ μ (k - 1) + 1)) =
      ∑ k ∈ Finset.Icc 1 (cornerCount μ + 1),
        laurentMonomial ((outsideCornerAt μ k).1 : ℤ) ((outsideCornerAt μ k).2 : ℤ) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [fst_outsideCornerAt_cast μ, snd_outsideCornerAt_cast μ]
  rw [h1, h2]

/-- **Dual corner polynomial identity (corner–addable form)** for every Young diagram `μ`. -/
theorem dualCornerPoly_eq_corners_sub_addables (μ : YoungDiagram) :
    dualCornerPoly μ =
      1 + (∑ c ∈ μ.corners, laurentMonomial (-((c.1 : ℤ) + 1)) (-((c.2 : ℤ) + 1))) -
        (∑ c ∈ μ.addables, laurentMonomial (-(c.1 : ℤ)) (-(c.2 : ℤ))) := by
  rw [← laurentInvolution_cornerPoly, cornerPoly_eq_corners_sub_addables μ, map_sub, map_add,
    map_one, map_sum, map_sum]
  simp only [laurentInvolution_laurentMonomial]

/-- **Dual corner polynomial identity (1-indexed sentinel sum form)** for every Young diagram `μ`.
-/
theorem dualCornerPoly_eq_sum_Icc (μ : YoungDiagram) :
    dualCornerPoly μ =
      1 + (∑ k ∈ Finset.Icc 1 (cornerCount μ),
          laurentMonomial (-(cornerRowZ μ k + 1)) (-(cornerColZ μ k + 1))) -
        (∑ k ∈ Finset.Icc 1 (cornerCount μ + 1),
          laurentMonomial (-(cornerRowZ μ k + 1)) (-(cornerColZ μ (k - 1) + 1))) := by
  rw [← laurentInvolution_cornerPoly, cornerPoly_eq_sum_Icc μ, map_sub, map_add, map_one, map_sum,
    map_sum]
  simp only [laurentInvolution_laurentMonomial]

/-- Conjugation swap on the box polynomial: $Q(\lambda') = \sigma(Q(\lambda))$. -/
theorem boxPoly_transpose (μ : YoungDiagram) :
    boxPoly μ.transpose = laurentSwapVars (boxPoly μ) := by
  simp only [boxPoly_def, map_sum, laurentSwapVars_laurentMonomial]
  refine Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (by simp) fun c _ ↦ by simp [Equiv.prodComm]

/-- Conjugation swap on the dual box polynomial: $\overline{Q}(\lambda') =
\sigma(\overline{Q}(\lambda))$. -/
theorem dualBoxPoly_transpose (μ : YoungDiagram) :
    dualBoxPoly μ.transpose = laurentSwapVars (dualBoxPoly μ) := by
  simp only [dualBoxPoly_def, map_sum, laurentSwapVars_laurentMonomial]
  refine Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (by simp) fun c _ ↦ by simp [Equiv.prodComm]

/-- Conjugation swap on the corner polynomial: $C(\lambda') = \sigma(C(\lambda))$. -/
theorem cornerPoly_transpose (μ : YoungDiagram) :
    cornerPoly μ.transpose = laurentSwapVars (cornerPoly μ) := by
  rw [cornerPoly_def, cornerPoly_def, boxPoly_transpose, map_mul, map_mul, map_sub, map_sub,
    map_one, laurentSwapVars_laurentMonomial, laurentSwapVars_laurentMonomial]; ring

/-- Conjugation swap on the dual corner polynomial: $\overline{C}(\lambda') =
\sigma(\overline{C}(\lambda))$. -/
theorem dualCornerPoly_transpose (μ : YoungDiagram) :
    dualCornerPoly μ.transpose = laurentSwapVars (dualCornerPoly μ) := by
  rw [dualCornerPoly_def, dualCornerPoly_def, dualBoxPoly_transpose, map_mul, map_mul, map_sub,
    map_sub, map_one, laurentSwapVars_laurentMonomial, laurentSwapVars_laurentMonomial]; ring

/-- Setting $r = 1$ annihilates `cornerPoly μ`. -/
theorem laurentEvalR1_cornerPoly (μ : YoungDiagram) : laurentEvalR1 (cornerPoly μ) = 0 := by
  rw [cornerPoly_def, map_mul, map_mul, map_sub, map_one, laurentEvalR1_laurentMonomial,
    AddMonoidAlgebra.one_def.symm, sub_self, mul_zero, zero_mul]

/-- Setting $s = 1$ annihilates `cornerPoly μ`. -/
theorem laurentEvalS1_cornerPoly (μ : YoungDiagram) : laurentEvalS1 (cornerPoly μ) = 0 := by
  rw [cornerPoly_def, map_mul, map_sub, map_one, laurentEvalS1_laurentMonomial,
    AddMonoidAlgebra.one_def.symm, sub_self, mul_zero]

/-- Evaluating `cornerPoly μ` at $(r, s) = (1, 1)$ yields $0$. -/
theorem laurentEval11_cornerPoly (μ : YoungDiagram) : laurentEval11 (cornerPoly μ) = 0 := by
  rw [cornerPoly_def, map_mul, map_sub, map_one, laurentEval11_laurentMonomial, sub_self, mul_zero]

/-- Evaluating `cornerPoly_eq_corners_sub_addables` at $(r, s) = (1, 1)$ recovers
$|\mathrm{Add}(\mu)| - |\mathrm{Cor}(\mu)| = 1$. -/
theorem card_addables_sub_cornerCount_eq_one (μ : YoungDiagram) :
    (μ.addables.card : ℤ) - (cornerCount μ : ℤ) = 1 := by
  have h := laurentEval11_cornerPoly μ
  rw [cornerPoly_eq_corners_sub_addables, map_sub, map_add, map_one, map_sum, map_sum] at h
  simp only [laurentEval11_laurentMonomial, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← cornerCount_def] at h
  omega

/-- Marginal row-length generating identity obtained by differentiating $C(\lambda)$ with respect
to $s$ at $s = 1$:
$$(1 - r) \sum_{i = 0}^{\lambda'_0 - 1} \lambda_i r^i
  = \sum_{k=1}^{m+1} (\gamma_{k-1} + 1) r^{\rho_k + 1}
    - \sum_{k=1}^m (\gamma_k + 1) r^{\rho_k + 1}.$$ -/
theorem laurentDsAt1_cornerPoly (μ : YoungDiagram) :
    (1 - AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)) *
        (∑ i ∈ Finset.range (μ.colLen 0), AddMonoidAlgebra.single (i : ℤ) (μ.rowLen i : ℤ)) =
      (∑ k ∈ Finset.Icc 1 (cornerCount μ + 1),
          AddMonoidAlgebra.single (cornerRowZ μ k + 1) (cornerColZ μ (k - 1) + 1)) -
        (∑ k ∈ Finset.Icc 1 (cornerCount μ),
          AddMonoidAlgebra.single (cornerRowZ μ k + 1) (cornerColZ μ k + 1)) := by
  have hlhs : -laurentDsAt1 (cornerPoly μ) =
      (1 - AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ)) *
        (∑ i ∈ Finset.range (μ.colLen 0), AddMonoidAlgebra.single (i : ℤ) (μ.rowLen i : ℤ)) := by
    rw [cornerPoly_def, laurentDsAt1_mul_one_sub_s, neg_neg, map_mul, map_sub, map_one,
      laurentEvalS1_laurentMonomial, mul_comm, boxPoly_def]
    congr 1
    have hcells : (∑ c ∈ μ.cells, laurentMonomial (c.1 : ℤ) (c.2 : ℤ)) =
        ∑ i ∈ Finset.range (μ.colLen 0), ∑ j ∈ Finset.Ico 0 (μ.rowLen i),
          laurentMonomial (i : ℤ) (j : ℤ) := by
      simpa only [toAdd_prod, toAdd_ofAdd, Nat.Ico_zero_eq_range] using
        congrArg Multiplicative.toAdd
          (μ.prod_cells_eq_prod_range (M := Multiplicative (AddMonoidAlgebra ℤ (ℤ × ℤ))) le_rfl
            fun c ↦ Multiplicative.ofAdd (laurentMonomial (c.1 : ℤ) (c.2 : ℤ)))
    rw [hcells, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    simp only [laurentEvalS1_laurentMonomial, Finset.sum_const, Nat.Ico_zero_eq_range,
      Finset.card_range, AddMonoidAlgebra.smul_single, nsmul_eq_mul, mul_one]
  have hrhs : -laurentDsAt1 (cornerPoly μ) =
      (∑ k ∈ Finset.Icc 1 (cornerCount μ + 1),
          AddMonoidAlgebra.single (cornerRowZ μ k + 1) (cornerColZ μ (k - 1) + 1)) -
        (∑ k ∈ Finset.Icc 1 (cornerCount μ),
          AddMonoidAlgebra.single (cornerRowZ μ k + 1) (cornerColZ μ k + 1)) := by
    conv_lhs => rw [cornerPoly_eq_sum_Icc]
    rw [map_sub, map_add, ← laurentMonomial_zero_zero, laurentDsAt1_laurentMonomial,
      AddMonoidAlgebra.single_zero, zero_add, map_sum, map_sum]
    simp only [laurentDsAt1_laurentMonomial, neg_sub]
  rw [← hlhs, hrhs]

/-- Mixed partial derivative identity $|\lambda| = \partial_r \partial_s C(\lambda)|_{r=s=1}$. -/
theorem card_eq_laurentDrDsAt11_cornerPoly (μ : YoungDiagram) :
    (μ.card : ℤ) = laurentDrDsAt11 (cornerPoly μ) := by
  rw [cornerPoly_def, laurentDrDsAt11_mul_one_sub, boxPoly_def, map_sum]; simp [YoungDiagram.card]

/-- Rectangle-decomposition area formula
$|\lambda| = \sum_{k=1}^m (\rho_k + 1)(\gamma_k - \gamma_{k-1})$. -/
theorem card_eq_sum_cornerRowZ_mul_sub_col (μ : YoungDiagram) :
    (μ.card : ℤ) = ∑ k ∈ Finset.Icc 1 (cornerCount μ),
        (cornerRowZ μ k + 1) * (cornerColZ μ k - cornerColZ μ (k - 1)) := by
  rw [card_eq_laurentDrDsAt11_cornerPoly, cornerPoly_eq_sum_Icc, map_sub, map_add,
    ← laurentMonomial_zero_zero, laurentDrDsAt11_laurentMonomial, mul_zero, zero_add,
    map_sum, map_sum]
  simp only [laurentDrDsAt11_laurentMonomial]
  have hsplit : Finset.Icc 1 (cornerCount μ + 1) =
      insert (cornerCount μ + 1) (Finset.Icc 1 (cornerCount μ)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : cornerCount μ + 1 ∉ Finset.Icc 1 (cornerCount μ) := by
    simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnot, cornerRowZ_succ_cornerCount μ, neg_add_cancel, zero_mul,
    zero_add, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Dual rectangle-decomposition area formula
$|\lambda| = \sum_{k=1}^m (\rho_k - \rho_{k+1})(\gamma_k + 1)$. -/
theorem card_eq_sum_sub_row_mul_cornerColZ (μ : YoungDiagram) :
    (μ.card : ℤ) = ∑ k ∈ Finset.Icc 1 (cornerCount μ),
        (cornerRowZ μ k - cornerRowZ μ (k + 1)) * (cornerColZ μ k + 1) := by
  rw [card_eq_laurentDrDsAt11_cornerPoly, cornerPoly_eq_sum_Icc, map_sub, map_add,
    ← laurentMonomial_zero_zero, laurentDrDsAt11_laurentMonomial, mul_zero, zero_add,
    map_sum, map_sum]
  simp only [laurentDrDsAt11_laurentMonomial]
  rw [sum_Icc_one_succ_shift (cornerCount μ)
    (fun k ↦ (cornerRowZ μ k + 1) * (cornerColZ μ (k - 1) + 1))]
  simp only [Nat.sub_self, cornerColZ_zero, neg_add_cancel, mul_zero, zero_add, Nat.add_sub_cancel,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

end LaurentPolynomials

/-! ### 4. Concrete Benchmark Verification on $\mu = (3, 2)$ -/

section BenchmarkThreeTwo

/-- The inside corners of $\mu = (3, 2)$ (`ofRowLens [3, 2] _`) are `(1, 1)` and `(0, 2)`. -/
theorem corners_ofRowLens_three_two :
    (ofRowLens [3, 2] (by decide)).corners = {(1, 1), (0, 2)} := by
  ext ⟨i, j⟩; rw [mem_corners, isCorner_def, Finset.mem_insert, Finset.mem_singleton]
  have hmem : ∀ r c : ℕ, (r, c) ∈ ofRowLens [3, 2] (by decide) ↔
      (r = 0 ∧ c < 3) ∨ (r = 1 ∧ c < 2) := fun r c ↦ by
    rw [mem_ofRowLens]; rcases r with _ | _ | r <;> simp
  simp only [hmem, Prod.mk.injEq]; omega

/-- The diagram $\mu = (3, 2)$ has `cornerCount = 2`. -/
theorem cornerCount_ofRowLens_three_two :
    cornerCount (ofRowLens [3, 2] (by decide)) = 2 := by
  rw [cornerCount_def, corners_ofRowLens_three_two]; decide

private lemma orderedCorner_three_two (i : Fin (cornerCount (ofRowLens [3, 2] (by decide)))) :
    orderedCorner (ofRowLens [3, 2] (by decide)) i = if i.val = 0 then (1, 1) else (0, 2) :=
  (congrFun (orderedCorner_unique_of_strictAnti (μ := ofRowLens [3, 2] (by decide))
    (fun i ↦ if i.val = 0 then (1, 1) else (0, 2))
    (fun i ↦ by rw [corners_ofRowLens_three_two]; split_ifs <;> simp)
    (fun a b hab ↦ by
      have := cornerCount_ofRowLens_three_two; have := a.isLt; have := b.isLt
      have : a.val < b.val := hab; dsimp only; split_ifs <;> omega)) i).symm

/-- On $\mu = (3, 2)$, $(\rho_1, \gamma_1) = (1, 1)$. -/
theorem cornerRowZ_cornerColZ_one_ofRowLens_three_two :
    (cornerRowZ (ofRowLens [3, 2] (by decide)) 1,
      cornerColZ (ofRowLens [3, 2] (by decide)) 1) = (1, 1) := by
  have hm := cornerCount_ofRowLens_three_two
  rw [cornerRowZ_of_le (by omega) (by omega), cornerColZ_of_le (by omega) (by omega),
    orderedCorner_three_two]; simp

/-- On $\mu = (3, 2)$, $(\rho_2, \gamma_2) = (0, 2)$. -/
theorem cornerRowZ_cornerColZ_two_ofRowLens_three_two :
    (cornerRowZ (ofRowLens [3, 2] (by decide)) 2,
      cornerColZ (ofRowLens [3, 2] (by decide)) 2) = (0, 2) := by
  have hm := cornerCount_ofRowLens_three_two
  rw [cornerRowZ_of_le (by omega) (by omega), cornerColZ_of_le (by omega) (by omega),
    orderedCorner_three_two]; simp

/-- On $\mu = (3, 2)$, `addables = {(2, 0), (1, 2), (0, 3)}`. -/
theorem addables_ofRowLens_three_two :
    (ofRowLens [3, 2] (by decide)).addables = {(2, 0), (1, 2), (0, 3)} := by
  set μ := ofRowLens [3, 2] (by decide)
  rw [← image_outsideCornerAt_Icc μ, cornerCount_ofRowLens_three_two,
    show Finset.Icc 1 (2 + 1) = {1, 2, 3} by decide]
  have hr1 : cornerRowZ μ 1 = 1 := congrArg Prod.fst cornerRowZ_cornerColZ_one_ofRowLens_three_two
  have hc1 : cornerColZ μ 1 = 1 := congrArg Prod.snd cornerRowZ_cornerColZ_one_ofRowLens_three_two
  have hr2 : cornerRowZ μ 2 = 0 := congrArg Prod.fst cornerRowZ_cornerColZ_two_ofRowLens_three_two
  have hc2 : cornerColZ μ 2 = 2 := congrArg Prod.snd cornerRowZ_cornerColZ_two_ofRowLens_three_two
  have hr3 : cornerRowZ μ 3 = -1 :=
    cornerRowZ_of_gt (μ := μ) (by rw [cornerCount_ofRowLens_three_two]; omega)
  simp [outsideCornerAt_def, hr1, hc1, hr2, hc2, hr3]

end BenchmarkThreeTwo
end PaperLib.YoungDiagram
