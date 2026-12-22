module

public import PaperLib.Combinatorics.IntegerTiling.PeriodicTiling
public import PaperLib.Computability.EffectiveAlgebra.Basic
public import Mathlib.Computability.RE
public import Mathlib.Data.Finsupp.Indicator

import Mathlib.Data.PNat.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Topology.Compactness.Compact
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.RE

/-!
# Wang Compactness and Decidability for Planar Integer Convolution Equations

This module establishes the computability-theoretic foundations of planar integer convolution
equations $f * a = g$ on $\mathbb{Z}^2$: a finite `Primcodable` input encoding
`PlanarConvolutionInput`, zero-loss representation of every finitely supported kernel $f$ and
lattice-periodic target $g$ (`exists_planarConvolutionInput_eq`), Wang's compactness theorem
reducing global $\{0, 1\}$-indicator solutions to finite square balls
(`exists_indicator_conv_eq_iff_forall_ball`), recursive enumerability of unsolvable instances and
periodic-solution instances, the resulting Post decidability theorem whenever every solvable
planar indicator equation admits a periodic solution, the canonical open decidability question
`PlanarBoundedIntConvDecidableConjecture` for bounded integer convolutions, and concrete positive
and negative benchmarks on $\mathbb{Z}^2$. All declarations hold under standard Lean axioms.

## Main declarations

* `AddCommGroup.PlanarConvolutionInput`,
  `AddCommGroup.PlanarConvolutionInput.equivEncodingTriple`,
  `AddCommGroup.PlanarConvolutionInput.equivProd`,
  `AddCommGroup.PlanarConvolutionInput.instPrimcodable`,
  `AddCommGroup.PlanarConvolutionInput.evalFinsupp`,
  `AddCommGroup.PlanarConvolutionInput.evalPeriodic`,
  `AddCommGroup.exists_planarConvolutionInput_eq`: finite syntactic encoding of finitely supported
  kernels $f : \mathbb{Z}^2 \to_0 \mathbb{Z}$ and lattice-periodic targets
  $g : \mathbb{Z}^2 \to \mathbb{Z}$, with realization of all pairs $(f, g)$.
* `AddCommGroup.HasPlanarIndicatorConvEq`,
  `AddCommGroup.HasPeriodicPlanarIndicatorConvEq`,
  `AddCommGroup.HasBoundedIntConvEq`: solvability predicates for $\{0, 1\}$-indicator,
  lattice-periodic $\{0, 1\}$-indicator, and uniformly bounded integer planar convolution equations.
* `AddCommGroup.exists_indicator_conv_eq_iff_forall_ball`: Wang's compactness theorem on
  $\mathbb{Z}^2 \to \mathrm{Bool}$.
* `AddCommGroup.rePred_not_exists_indicator_conv_eq`,
  `AddCommGroup.rePred_exists_periodic_indicator_conv_eq`,
  `AddCommGroup.computablePred_exists_indicator_conv_eq_of_forall_periodic`:
  Wang's semi-decidability and decidability-from-periodicity theorem.
* `AddCommGroup.PlanarBoundedIntConvDecidableConjecture`,
  `AddCommGroup.hasPeriodicPlanarIndicatorConvEq_pair_const_one`,
  `AddCommGroup.not_hasPlanarIndicatorConvEq_zero_const_one`: canonical decidability question for
  bounded integer convolutions and concrete positive and negative planar benchmarks.

## Formalization notes

None.

## References

* Rachel Greenfeld, Terence Tao, *Some variants of the periodic tiling conjecture*,
  arXiv:2505.06757 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace AddCommGroup

/-! ### Computable planar convolution inputs and solvability predicates -/

/-- A finite syntactic encoding of a planar integer convolution problem $(f, g)$ on
$\mathbb{Z}^2$: `fList` lists weighted kernel pairs $((y_1, y_2), c)$, `q : ℕ+` specifies a
square period lattice $(q\mathbb{Z})^2$, and `gList` tabulates the values of $g$ on
$\{0, \dots, q - 1\}^2$ in row-major order. -/
@[ext]
structure PlanarConvolutionInput where
  /-- Coordinate-weight pairs `((y₁, y₂), c)` whose sum defines the kernel $f$. -/
  fList : List ((ℤ × ℤ) × ℤ)
  /-- Positive common period `q : ℕ+` of the target function $g$. -/
  q : ℕ+
  /-- Row-major table of values of $g$ on $\{0, \dots, q - 1\}^2$, defaulted by `0`. -/
  gList : List ℤ

/-- Canonical equivalence between `PlanarConvolutionInput` and the triple product
`List ((ℤ × ℤ) × ℤ) × ℕ × List ℤ` via `Equiv.pnatEquivNat`.

This is a computability-theoretic syntactic encoding of planar convolution inputs, mathematically
distinct from `Quiver.DisjointCopies.equivProd` on disjoint copies of a quiver. -/
def PlanarConvolutionInput.equivEncodingTriple :
    PlanarConvolutionInput ≃ List ((ℤ × ℤ) × ℤ) × ℕ × List ℤ where
  toFun inp := (inp.fList, Equiv.pnatEquivNat inp.q, inp.gList)
  invFun t := ⟨t.1, Equiv.pnatEquivNat.symm t.2.1, t.2.2⟩
  left_inv inp := by cases inp; simp
  right_inv t := by rcases t with ⟨_, _, _⟩; simp

/-- Forward evaluation of `PlanarConvolutionInput.equivEncodingTriple`. -/
@[simp]
theorem PlanarConvolutionInput.equivEncodingTriple_apply (inp : PlanarConvolutionInput) :
    inp.equivEncodingTriple = (inp.fList, Equiv.pnatEquivNat inp.q, inp.gList) := by
  rfl

/-- Inverse evaluation of `PlanarConvolutionInput.equivEncodingTriple`. -/
@[simp]
theorem PlanarConvolutionInput.equivEncodingTriple_symm_apply
    (t : List ((ℤ × ℤ) × ℤ) × ℕ × List ℤ) :
    PlanarConvolutionInput.equivEncodingTriple.symm t =
      ⟨t.1, Equiv.pnatEquivNat.symm t.2.1, t.2.2⟩ := by
  rfl

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Transparent compatibility alias for `PlanarConvolutionInput.equivEncodingTriple`. Distinct from
`Quiver.DisjointCopies.equivProd` on disjoint quiver copies. -/
abbrev PlanarConvolutionInput.equivProd :
    PlanarConvolutionInput ≃ List ((ℤ × ℤ) × ℤ) × ℕ × List ℤ :=
  PlanarConvolutionInput.equivEncodingTriple

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `PlanarConvolutionInput.equivEncodingTriple_apply`. -/
theorem PlanarConvolutionInput.equivProd_apply (inp : PlanarConvolutionInput) :
    inp.equivProd = (inp.fList, Equiv.pnatEquivNat inp.q, inp.gList) :=
  inp.equivEncodingTriple_apply

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `PlanarConvolutionInput.equivEncodingTriple_symm_apply`. -/
theorem PlanarConvolutionInput.equivProd_symm_apply
    (t : List ((ℤ × ℤ) × ℤ) × ℕ × List ℤ) :
    PlanarConvolutionInput.equivProd.symm t = ⟨t.1, Equiv.pnatEquivNat.symm t.2.1, t.2.2⟩ :=
  PlanarConvolutionInput.equivEncodingTriple_symm_apply t

/-- Canonical `Primcodable` encoding of `PlanarConvolutionInput` via `ℕ+ ≃ ℕ`. -/
instance PlanarConvolutionInput.instPrimcodable : Primcodable PlanarConvolutionInput :=
  Primcodable.ofEquiv (List ((ℤ × ℤ) × ℤ) × ℕ × List ℤ)
    PlanarConvolutionInput.equivEncodingTriple

private noncomputable def evalFinsuppList (L : List ((ℤ × ℤ) × ℤ)) : (ℤ × ℤ) →₀ ℤ :=
  L.foldr (fun p acc ↦ acc + Finsupp.single p.1 p.2) 0

private lemma evalFinsuppList_apply (L : List ((ℤ × ℤ) × ℤ)) (z : ℤ × ℤ) :
    evalFinsuppList L z = ((L.filter fun p ↦ p.1 == z).map Prod.snd).sum := by
  induction L with
  | nil => simp [evalFinsuppList]
  | cons p L ih =>
      simp only [evalFinsuppList, List.foldr_cons] at ih ⊢
      rw [FunLike.coe_add, Pi.add_apply, ih, List.filter_cons]
      by_cases hp : p.1 = z
      · simp [hp, add_comm]
      · simp [hp]

private lemma sum_evalFinsuppList_mul (L : List ((ℤ × ℤ) × ℤ)) (φ : ℤ × ℤ → ℤ) :
    (∑ y ∈ (evalFinsuppList L).support, evalFinsuppList L y * φ y) =
      (L.map fun p ↦ p.2 * φ p.1).sum := by
  induction L with
  | nil => simp [evalFinsuppList]
  | cons p L ih =>
      change (evalFinsuppList (p :: L)).sum (fun y c ↦ c * φ y) = _
      have hadd : evalFinsuppList (p :: L) = evalFinsuppList L + Finsupp.single p.1 p.2 := rfl
      rw [hadd, Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        Finsupp.sum_single_index (zero_mul _)]
      change (∑ y ∈ (evalFinsuppList L).support, evalFinsuppList L y * φ y) + p.2 * φ p.1 =
        p.2 * φ p.1 + (L.map fun q ↦ q.2 * φ q.1).sum
      rw [ih, add_comm]

/-- The finitely supported integer kernel $f : \mathbb{Z}^2 \to_0 \mathbb{Z}$ encoded by
`inp.fList`. -/
noncomputable def PlanarConvolutionInput.evalFinsupp (inp : PlanarConvolutionInput) :
    (ℤ × ℤ) →₀ ℤ :=
  evalFinsuppList inp.fList

theorem PlanarConvolutionInput.evalFinsupp_def (inp : PlanarConvolutionInput) :
    inp.evalFinsupp = inp.fList.foldr (fun p acc ↦ acc + Finsupp.single p.1 p.2) 0 := by
  rfl

@[simp]
theorem PlanarConvolutionInput.evalFinsupp_apply (inp : PlanarConvolutionInput) (z : ℤ × ℤ) :
    inp.evalFinsupp z = ((inp.fList.filter fun p ↦ p.1 == z).map Prod.snd).sum := by
  exact evalFinsuppList_apply inp.fList z

/-- The $(q\mathbb{Z})^2$-periodic integer target function $g : \mathbb{Z}^2 \to \mathbb{Z}$
decoded from `inp.q` and `inp.gList`. -/
def PlanarConvolutionInput.evalPeriodic (inp : PlanarConvolutionInput) (x : ℤ × ℤ) : ℤ :=
  inp.gList.getD ((x.1 % (inp.q : ℤ)).toNat * (inp.q : ℕ) + (x.2 % (inp.q : ℤ)).toNat) 0

theorem PlanarConvolutionInput.evalPeriodic_def (inp : PlanarConvolutionInput) :
    inp.evalPeriodic = fun x : ℤ × ℤ ↦
      inp.gList.getD
        ((x.1 % (inp.q : ℤ)).toNat * (inp.q : ℕ) + (x.2 % (inp.q : ℤ)).toNat) 0 := by
  rfl

theorem PlanarConvolutionInput.evalPeriodic_apply (inp : PlanarConvolutionInput)
    (x : ℤ × ℤ) :
    inp.evalPeriodic x =
      inp.gList.getD
        ((x.1 % (inp.q : ℤ)).toNat * (inp.q : ℕ) + (x.2 % (inp.q : ℤ)).toNat) 0 := by
  rfl

/-- Shifting the argument of `inp.evalPeriodic` by any $\mathbb{Z}$-multiple of the period `inp.q`
leaves its value unchanged. -/
theorem PlanarConvolutionInput.evalPeriodic_add_zsmul (inp : PlanarConvolutionInput)
    (x z : ℤ × ℤ) :
    inp.evalPeriodic (x + (inp.q : ℤ) • z) = inp.evalPeriodic x := by
  simp only [evalPeriodic_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  rw [mul_comm (inp.q : ℤ) z.1, mul_comm (inp.q : ℤ) z.2, Int.add_mul_emod_self_right,
    Int.add_mul_emod_self_right]

/-- Shifting the argument of `inp.evalPeriodic` by any $\mathbb{N}$-multiple of the period `inp.q`
leaves its value unchanged. -/
theorem PlanarConvolutionInput.evalPeriodic_add_nsmul (inp : PlanarConvolutionInput)
    (x z : ℤ × ℤ) :
    inp.evalPeriodic (x + (inp.q : ℕ) • z) = inp.evalPeriodic x := by
  simpa [natCast_zsmul] using inp.evalPeriodic_add_zsmul x z

private lemma zmultiples_finiteIndex_of_pos {m : ℕ} (hm : 0 < m) :
    (AddSubgroup.zmultiples (m : ℤ)).FiniteIndex := by
  rw [AddSubgroup.finiteIndex_iff, Int.index_zmultiples, Int.natAbs_natCast]
  exact hm.ne'

private lemma squareLattice_finiteIndex {m : ℕ} (hm : 0 < m) :
    ((AddSubgroup.zmultiples (m : ℤ)).prod (AddSubgroup.zmultiples (m : ℤ))).FiniteIndex := by
  have : (AddSubgroup.zmultiples (m : ℤ)).FiniteIndex := zmultiples_finiteIndex_of_pos hm
  infer_instance

/-- For every input `inp`, `inp.evalPeriodic` is lattice-periodic on $\mathbb{Z}^2$. -/
theorem PlanarConvolutionInput.isLatticePeriodicFun_evalPeriodic
    (inp : PlanarConvolutionInput) :
    IsLatticePeriodicFun (ℤ × ℤ) inp.evalPeriodic := by
  rw [isLatticePeriodicFun_iff]
  refine ⟨(AddSubgroup.zmultiples (inp.q : ℤ)).prod (AddSubgroup.zmultiples (inp.q : ℤ)),
    squareLattice_finiteIndex inp.q.pos, fun x γ hγ ↦ ?_⟩
  rw [AddSubgroup.mem_prod, AddSubgroup.mem_zmultiples_iff, AddSubgroup.mem_zmultiples_iff] at hγ
  rcases hγ with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rw [zsmul_eq_mul, Int.cast_id] at ha hb
  have hγ_eq : γ = (inp.q : ℤ) • (a, b) := by
    ext <;> simp [ha, hb, mul_comm]
  rw [hγ_eq, inp.evalPeriodic_add_zsmul]

private lemma exists_pos_zsmul_mem_of_finiteIndex {Γ : AddSubgroup (ℤ × ℤ)}
    (hΓ : Γ.FiniteIndex) :
    ∃ m : ℕ, 0 < m ∧ ∀ z : ℤ × ℤ, (m : ℤ) • z ∈ Γ := by
  obtain ⟨m₁, hm₁_pos, _, hm₁⟩ :=
    AddSubgroup.exists_nsmul_mem_of_index_ne_zero hΓ.index_ne_zero ((1 : ℤ), (0 : ℤ))
  obtain ⟨m₂, hm₂_pos, _, hm₂⟩ :=
    AddSubgroup.exists_nsmul_mem_of_index_ne_zero hΓ.index_ne_zero ((0 : ℤ), (1 : ℤ))
  refine ⟨m₁ * m₂, Nat.mul_pos hm₁_pos hm₂_pos, fun z ↦ ?_⟩
  have h10 : ((m₁ * m₂ : ℕ) : ℤ) • ((1 : ℤ), (0 : ℤ)) ∈ Γ := by
    rw [natCast_zsmul, mul_nsmul]
    exact Γ.nsmul_mem hm₁ m₂
  have h01 : ((m₁ * m₂ : ℕ) : ℤ) • ((0 : ℤ), (1 : ℤ)) ∈ Γ := by
    rw [natCast_zsmul, mul_comm m₁ m₂, mul_nsmul]
    exact Γ.nsmul_mem hm₂ m₁
  have hz : z = z.1 • ((1 : ℤ), (0 : ℤ)) + z.2 • ((0 : ℤ), (1 : ℤ)) := by
    ext <;> simp
  have hsplit : ((m₁ * m₂ : ℕ) : ℤ) • z =
      z.1 • (((m₁ * m₂ : ℕ) : ℤ) • ((1 : ℤ), (0 : ℤ))) +
        z.2 • (((m₁ * m₂ : ℕ) : ℤ) • ((0 : ℤ), (1 : ℤ))) := by
    conv_lhs => rw [hz]
    rw [smul_add, smul_comm z.1, smul_comm z.2]
  rw [hsplit]
  exact Γ.add_mem (Γ.zsmul_mem h10 z.1) (Γ.zsmul_mem h01 z.2)

private lemma evalFinsuppList_map_support (f : (ℤ × ℤ) →₀ ℤ) :
    evalFinsuppList (f.support.toList.map fun y ↦ (y, f y)) = f := by
  have haux : ∀ (l : List (ℤ × ℤ)) (z : ℤ × ℤ), l.Nodup →
      evalFinsuppList (l.map fun y ↦ (y, f y)) z = if z ∈ l then f z else 0 := by
    intro l z hl
    induction l with
    | nil => simp [evalFinsuppList]
    | cons y l ih =>
        rw [List.nodup_cons] at hl
        rw [List.map_cons, evalFinsuppList, List.foldr_cons]
        change (evalFinsuppList (l.map fun u ↦ (u, f u)) + Finsupp.single y (f y)) z = _
        rw [FunLike.coe_add, Pi.add_apply, ih hl.2]
        by_cases hzy : z = y
        · subst hzy
          simp [hl.1]
        · simp [hzy]
  ext z
  rw [haux f.support.toList z f.support.nodup_toList]
  by_cases hz : z ∈ f.support
  · simp [hz]
  · simp [hz, Finsupp.notMem_support_iff.mp hz]

/-- Every finitely supported kernel $f : \mathbb{Z}^2 \to_0 \mathbb{Z}$ and every
lattice-periodic target $g : \mathbb{Z}^2 \to \mathbb{Z}$ are realized exactly by some
`PlanarConvolutionInput`. -/
theorem exists_planarConvolutionInput_eq (f : (ℤ × ℤ) →₀ ℤ) {g : ℤ × ℤ → ℤ}
    (hg : IsLatticePeriodicFun (ℤ × ℤ) g) :
    ∃ inp : PlanarConvolutionInput, inp.evalFinsupp = f ∧ inp.evalPeriodic = g := by
  rw [isLatticePeriodicFun_iff] at hg
  rcases hg with ⟨Γ, hΓ, hper⟩
  obtain ⟨m, hm_pos, hm⟩ := exists_pos_zsmul_mem_of_finiteIndex hΓ
  let q : ℕ+ := ⟨m, hm_pos⟩
  let gList : List ℤ :=
    (List.range (m * m)).map fun k ↦ g (((k / m : ℕ) : ℤ), ((k % m : ℕ) : ℤ))
  refine ⟨⟨f.support.toList.map fun y ↦ (y, f y), q, gList⟩, ?_, ?_⟩
  · rw [PlanarConvolutionInput.evalFinsupp_def]
    exact evalFinsuppList_map_support f
  · ext x
    have hm_posZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm_pos
    set i : ℕ := (x.1 % (m : ℤ)).toNat
    set j : ℕ := (x.2 % (m : ℤ)).toNat
    have hi_cast : (i : ℤ) = x.1 % (m : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg x.1 hm_posZ.ne')
    have hj_cast : (j : ℤ) = x.2 % (m : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg x.2 hm_posZ.ne')
    have hi_lt : i < m := by
      have h := Int.emod_lt_of_pos x.1 hm_posZ
      omega
    have hj_lt : j < m := by
      have h := Int.emod_lt_of_pos x.2 hm_posZ
      omega
    have hk_lt : i * m + j < m * m := by
      calc
        i * m + j < i * m + m := Nat.add_lt_add_left hj_lt _
        _ = (i + 1) * m := (Nat.succ_mul i m).symm
        _ ≤ m * m := Nat.mul_le_mul_right m hi_lt
    have hk_div : (i * m + j) / m = i := by
      rw [add_comm (i * m) j, mul_comm i m, Nat.add_mul_div_left j i hm_pos,
        Nat.div_eq_of_lt hj_lt, zero_add]
    have hk_mod : (i * m + j) % m = j := by
      rw [mul_comm i m, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
    have hget : gList.getD (i * m + j) 0 = g ((i : ℤ), (j : ℤ)) := by
      simp only [gList, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hk_lt, Option.map_some, Option.getD_some, hk_div, hk_mod]
    have hx_eq : x = ((i : ℤ), (j : ℤ)) + (m : ℤ) • (x.1 / (m : ℤ), x.2 / (m : ℤ)) := by
      ext
      · have h := Int.emod_add_mul_ediv x.1 (m : ℤ)
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        omega
      · have h := Int.emod_add_mul_ediv x.2 (m : ℤ)
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        omega
    rw [PlanarConvolutionInput.evalPeriodic_apply]
    change gList.getD ((x.1 % (m : ℤ)).toNat * m + (x.2 % (m : ℤ)).toNat) 0 = g x
    rw [show (x.1 % (m : ℤ)).toNat * m + (x.2 % (m : ℤ)).toNat = i * m + j from rfl, hget,
      hx_eq]
    exact (hper ((i : ℤ), (j : ℤ)) _ (hm _)).symm

/-- Existence of a $\{0, 1\}$-indicator solution $A \subseteq \mathbb{Z}^2$ to the planar
convolution equation $\sum_{y \in \mathrm{supp}(f)} f(y)\,\mathbf{1}_A(x - y) = g(x)$. -/
def HasPlanarIndicatorConvEq (f : (ℤ × ℤ) →₀ ℤ) (g : ℤ × ℤ → ℤ) : Prop :=
  ∃ A : Set (ℤ × ℤ), ∀ x : ℤ × ℤ,
    (∑ y ∈ f.support, f y * A.indicator (1 : ℤ × ℤ → ℤ) (x - y)) = g x

lemma hasPlanarIndicatorConvEq_def (f : (ℤ × ℤ) →₀ ℤ) (g : ℤ × ℤ → ℤ) :
    HasPlanarIndicatorConvEq f g =
      (∃ A : Set (ℤ × ℤ), ∀ x : ℤ × ℤ,
        (∑ y ∈ f.support, f y * A.indicator (1 : ℤ × ℤ → ℤ) (x - y)) = g x) := by
  rfl

@[simp, grind =]
lemma hasPlanarIndicatorConvEq_iff {f : (ℤ × ℤ) →₀ ℤ} {g : ℤ × ℤ → ℤ} :
    HasPlanarIndicatorConvEq f g ↔
      ∃ A : Set (ℤ × ℤ), ∀ x : ℤ × ℤ,
        (∑ y ∈ f.support, f y * A.indicator (1 : ℤ × ℤ → ℤ) (x - y)) = g x := by
  rfl

/-- Existence of a lattice-periodic $\{0, 1\}$-indicator solution $A \subseteq \mathbb{Z}^2$
to the planar convolution equation $f * \mathbf{1}_A = g$. -/
def HasPeriodicPlanarIndicatorConvEq (f : (ℤ × ℤ) →₀ ℤ) (g : ℤ × ℤ → ℤ) : Prop :=
  ∃ A : Set (ℤ × ℤ), IsLatticePeriodicSet (ℤ × ℤ) A ∧
    ∀ x : ℤ × ℤ, (∑ y ∈ f.support, f y * A.indicator (1 : ℤ × ℤ → ℤ) (x - y)) = g x

lemma hasPeriodicPlanarIndicatorConvEq_def (f : (ℤ × ℤ) →₀ ℤ) (g : ℤ × ℤ → ℤ) :
    HasPeriodicPlanarIndicatorConvEq f g =
      (∃ A : Set (ℤ × ℤ), IsLatticePeriodicSet (ℤ × ℤ) A ∧
        ∀ x : ℤ × ℤ, (∑ y ∈ f.support, f y * A.indicator (1 : ℤ × ℤ → ℤ) (x - y)) = g x) := by
  rfl

@[simp, grind =]
lemma hasPeriodicPlanarIndicatorConvEq_iff {f : (ℤ × ℤ) →₀ ℤ} {g : ℤ × ℤ → ℤ} :
    HasPeriodicPlanarIndicatorConvEq f g ↔
      ∃ A : Set (ℤ × ℤ), IsLatticePeriodicSet (ℤ × ℤ) A ∧
        ∀ x : ℤ × ℤ, (∑ y ∈ f.support, f y * A.indicator (1 : ℤ × ℤ → ℤ) (x - y)) = g x := by
  rfl

/-- Existence of a uniformly bounded integer solution $a : \mathbb{Z}^2 \to \mathbb{Z}$ to the
planar convolution equation $f * a = g$. -/
def HasBoundedIntConvEq (f : (ℤ × ℤ) →₀ ℤ) (g : ℤ × ℤ → ℤ) : Prop :=
  ∃ (a : ℤ × ℤ → ℤ) (M : ℕ), (∀ x : ℤ × ℤ, (a x).natAbs ≤ M) ∧
    ∀ x : ℤ × ℤ, (∑ y ∈ f.support, f y * a (x - y)) = g x

lemma hasBoundedIntConvEq_def (f : (ℤ × ℤ) →₀ ℤ) (g : ℤ × ℤ → ℤ) :
    HasBoundedIntConvEq f g =
      (∃ (a : ℤ × ℤ → ℤ) (M : ℕ), (∀ x : ℤ × ℤ, (a x).natAbs ≤ M) ∧
        ∀ x : ℤ × ℤ, (∑ y ∈ f.support, f y * a (x - y)) = g x) := by
  rfl

@[simp, grind =]
lemma hasBoundedIntConvEq_iff {f : (ℤ × ℤ) →₀ ℤ} {g : ℤ × ℤ → ℤ} :
    HasBoundedIntConvEq f g ↔
      ∃ (a : ℤ × ℤ → ℤ) (M : ℕ), (∀ x : ℤ × ℤ, (a x).natAbs ≤ M) ∧
        ∀ x : ℤ × ℤ, (∑ y ∈ f.support, f y * a (x - y)) = g x := by
  rfl

/-! ### Wang's compactness theorem -/

private lemma indicator_decide_eq_ite (A : Set (ℤ × ℤ)) [DecidablePred (· ∈ A)]
    (z : ℤ × ℤ) :
    A.indicator (1 : ℤ × ℤ → ℤ) z = if decide (z ∈ A) then (1 : ℤ) else 0 := by
  by_cases hz : z ∈ A <;> simp [hz]

/-- **Wang's compactness theorem** for planar $\{0, 1\}$-indicator convolution equations: a global
solution $A \subseteq \mathbb{Z}^2$ exists if and only if for every radius $R \in \mathbb{N}$
there is a Boolean assignment $B : \mathbb{Z}^2 \to \mathrm{Bool}$ satisfying the convolution
equation on the square $[-R, R]^2$. -/
theorem exists_indicator_conv_eq_iff_forall_ball (f : (ℤ × ℤ) →₀ ℤ) (g : ℤ × ℤ → ℤ) :
    HasPlanarIndicatorConvEq f g ↔
      ∀ R : ℕ, ∃ B : ℤ × ℤ → Bool,
        ∀ x : ℤ × ℤ, x.1.natAbs ≤ R → x.2.natAbs ≤ R →
          (∑ y ∈ f.support, f y * if B (x - y) then (1 : ℤ) else 0) = g x := by
  classical
  rw [hasPlanarIndicatorConvEq_iff]
  constructor
  · rintro ⟨A, hA⟩ R
    refine ⟨fun z ↦ decide (z ∈ A), fun x _ _ ↦ ?_⟩
    simpa [indicator_decide_eq_ite A] using hA x
  · intro hball
    let K (R : ℕ) : Set ((ℤ × ℤ) → Bool) :=
      {B | ∀ x : ℤ × ℤ, x.1.natAbs ≤ R → x.2.natAbs ≤ R →
        (∑ y ∈ f.support, f y * if B (x - y) then (1 : ℤ) else 0) = g x}
    have htd : ∀ R : ℕ, K (R + 1) ⊆ K R := fun R B hB x hx1 hx2 ↦
      hB x (hx1.trans (Nat.le_succ R)) (hx2.trans (Nat.le_succ R))
    have htn : ∀ R : ℕ, (K R).Nonempty := hball
    have htcl : ∀ R : ℕ, IsClosed (K R) := fun R ↦ by
      have heq : K R = ⋂ x : {x : ℤ × ℤ // x.1.natAbs ≤ R ∧ x.2.natAbs ≤ R},
          {B : (ℤ × ℤ) → Bool |
            (∑ y ∈ f.support, f y * if B (x.val - y) then (1 : ℤ) else 0) = g x.val} := by
        ext B
        simp [K]
      rw [heq]
      refine isClosed_iInter fun x ↦ ?_
      let ev : ((ℤ × ℤ) → Bool) → (f.support → Bool) := fun B y ↦ B (x.val - y.val)
      have hev : Continuous ev := continuous_pi fun y ↦ continuous_apply (x.val - y.val)
      let U : Set (f.support → Bool) :=
        {v | (∑ y : f.support, f y.val * if v y then (1 : ℤ) else 0) = g x.val}
      have hU : IsClosed U := isClosed_discrete U
      have hpre : ev ⁻¹' U = {B : (ℤ × ℤ) → Bool |
          (∑ y ∈ f.support, f y * if B (x.val - y) then (1 : ℤ) else 0) = g x.val} := by
        ext B
        simp only [Set.mem_preimage, U, Set.mem_ofPred_eq, ev]
        rw [Finset.sum_coe_sort f.support fun y ↦ f y * if B (x.val - y) then (1 : ℤ) else 0]
      exact hpre ▸ hU.preimage hev
    have ht0 : IsCompact (K 0) := (htcl 0).isCompact
    obtain ⟨B, hB⟩ :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K htd htn ht0 htcl
    refine ⟨{z : ℤ × ℤ | B z = true}, fun x ↦ ?_⟩
    have hBx := Set.mem_iInter.mp hB (max x.1.natAbs x.2.natAbs) x
      (le_max_left _ _) (le_max_right _ _)
    refine Eq.trans ?_ hBx
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases h : B (x - y) = true <;> simp [h]

/-! ### Wang's semi-decidability and decidability-from-periodicity theorem -/

private lemma primrec_int_toNat : Primrec Int.toNat :=
  (Primrec.sumCasesOn Computability.primrec_intEquivNatSumNat Primrec.snd.to₂
    (Primrec.const 0).to₂).of_eq fun z ↦ by cases z <;> rfl

private def intEmodToNat (z : ℤ) (m : ℕ) : ℕ :=
  (z % (m : ℤ)).toNat

private lemma intEmodToNat_ofNat (n m : ℕ) : intEmodToNat (n : ℤ) m = n % m := by
  rw [intEmodToNat, ← Int.natCast_emod, Int.toNat_natCast]

private lemma intEmodToNat_negSucc (n m : ℕ) :
    intEmodToNat (Int.negSucc n) m = if m = 0 then 0 else m - 1 - n % m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [intEmodToNat]
  · simp only [hm.ne', ↓reduceIte, intEmodToNat]
    have hdiv : (n : ℤ) = (m : ℤ) * ((n / m : ℕ) : ℤ) + ((n % m : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod n m).symm
    have hshift :
        Int.negSucc n + ((n / m + 1 : ℕ) : ℤ) * (m : ℤ) = ((m - 1 - n % m : ℕ) : ℤ) := by
      have hneg : Int.negSucc n = -((n : ℤ) + 1) := Int.negSucc_eq n
      have hmod_le : n % m + 1 ≤ m := Nat.mod_lt n hm
      have hcast : ((m - 1 - n % m : ℕ) : ℤ) = (m : ℤ) - 1 - ((n % m : ℕ) : ℤ) := by
        omega
      rw [hneg, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        mul_comm ((n / m : ℕ) : ℤ) (m : ℤ), hcast]
      omega
    have hsmall : (0 : ℤ) ≤ ((m - 1 - n % m : ℕ) : ℤ) ∧
        ((m - 1 - n % m : ℕ) : ℤ) < (m : ℤ) := by
      constructor
      · exact Int.natCast_nonneg _
      · exact_mod_cast (by omega : m - 1 - n % m < m)
    have heq : Int.negSucc n % (m : ℤ) = ((m - 1 - n % m : ℕ) : ℤ) := by
      calc
        Int.negSucc n % (m : ℤ)
            = (Int.negSucc n + ((n / m + 1 : ℕ) : ℤ) * (m : ℤ)) % (m : ℤ) :=
              (Int.add_mul_emod_self_right _ _ _).symm
        _ = ((m - 1 - n % m : ℕ) : ℤ) % (m : ℤ) := by rw [hshift]
        _ = ((m - 1 - n % m : ℕ) : ℤ) := Int.emod_eq_of_lt hsmall.1 hsmall.2
    rw [heq, Int.toNat_natCast]

private lemma primrec₂_intEmodToNat : Primrec₂ intEmodToNat := by
  have hpos : Primrec fun p : (ℤ × ℕ) × ℕ ↦ p.2 % p.1.2 :=
    Primrec.nat_mod.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  have hneg : Primrec fun p : (ℤ × ℕ) × ℕ ↦
      if p.1.2 = 0 then 0 else p.1.2 - 1 - p.2 % p.1.2 :=
    Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 0))
      (Primrec.const 0)
      (Primrec.nat_sub.comp
        (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1))
        (Primrec.nat_mod.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))
  refine Primrec₂.mk <| (Primrec.sumCasesOn
    (Computability.primrec_intEquivNatSumNat.comp Primrec.fst) hpos.to₂ hneg.to₂).of_eq
    fun p ↦ ?_
  rcases p with ⟨z, m⟩
  cases z with
  | ofNat n => exact (intEmodToNat_ofNat n m).symm
  | negSucc n => exact (intEmodToNat_negSucc n m).symm

private lemma primrec_planarInput_equiv :
    Primrec PlanarConvolutionInput.equivEncodingTriple := by
  exact Primrec.of_equiv (e := PlanarConvolutionInput.equivEncodingTriple)

private lemma primrec_planarInput_fList : Primrec PlanarConvolutionInput.fList :=
  (Primrec.fst.comp primrec_planarInput_equiv).of_eq fun inp ↦ by
    rw [PlanarConvolutionInput.equivEncodingTriple_apply]

private lemma primrec_planarInput_q_val :
    Primrec (fun inp : PlanarConvolutionInput ↦ (inp.q : ℕ)) :=
  (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp primrec_planarInput_equiv))).of_eq
    fun inp ↦ by
      rw [PlanarConvolutionInput.equivEncodingTriple_apply]
      exact PNat.natPred_add_one inp.q

private lemma primrec_planarInput_gList : Primrec PlanarConvolutionInput.gList :=
  (Primrec.snd.comp (Primrec.snd.comp primrec_planarInput_equiv)).of_eq fun inp ↦ by
    rw [PlanarConvolutionInput.equivEncodingTriple_apply]

private lemma computable₂_evalPeriodic : Computable₂ PlanarConvolutionInput.evalPeriodic := by
  refine Computable₂.mk ?_
  have hx1 : Computable fun p : PlanarConvolutionInput × (ℤ × ℤ) ↦
      intEmodToNat p.2.1 (p.1.q : ℕ) :=
    primrec₂_intEmodToNat.to_comp.comp
      (Computable.fst.comp Computable.snd) (primrec_planarInput_q_val.to_comp.comp Computable.fst)
  have hx2 : Computable fun p : PlanarConvolutionInput × (ℤ × ℤ) ↦
      intEmodToNat p.2.2 (p.1.q : ℕ) :=
    primrec₂_intEmodToNat.to_comp.comp
      (Computable.snd.comp Computable.snd) (primrec_planarInput_q_val.to_comp.comp Computable.fst)
  have hidx : Computable fun p : PlanarConvolutionInput × (ℤ × ℤ) ↦
      (p.2.1 % (p.1.q : ℤ)).toNat * (p.1.q : ℕ) + (p.2.2 % (p.1.q : ℤ)).toNat :=
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp hx1 (primrec_planarInput_q_val.to_comp.comp Computable.fst))
      hx2).of_eq fun _ ↦ rfl
  exact ((Primrec.list_getD (0 : ℤ)).to_comp.comp
    (primrec_planarInput_gList.to_comp.comp Computable.fst) hidx).of_eq fun p ↦
    (p.1.evalPeriodic_apply p.2).symm

private def fRadius (L : List ((ℤ × ℤ) × ℤ)) : ℕ :=
  L.foldr (fun p acc ↦ max acc (max p.1.1.natAbs p.1.2.natAbs)) 0

private lemma le_fRadius_of_mem {L : List ((ℤ × ℤ) × ℤ)} {p : (ℤ × ℤ) × ℤ} (hp : p ∈ L) :
    p.1.1.natAbs ≤ fRadius L ∧ p.1.2.natAbs ≤ fRadius L := by
  induction L with
  | nil => simp at hp
  | cons q L ih =>
      simp only [fRadius, List.foldr_cons]
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨(le_max_left _ _).trans (le_max_right _ _),
          (le_max_right _ _).trans (le_max_right _ _)⟩
      · obtain ⟨h1, h2⟩ := ih hp'
        exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _)⟩

private lemma primrec_fRadius : Primrec fRadius := by
  have hop : Primrec₂ fun (_ : List ((ℤ × ℤ) × ℤ)) (q : ((ℤ × ℤ) × ℤ) × ℕ) ↦
      max q.2 (max q.1.1.1.natAbs q.1.1.2.natAbs) :=
    Primrec.nat_max.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.nat_max.comp
        (Computability.primrec_int_natAbs.comp
          (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))))
        (Computability.primrec_int_natAbs.comp
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))))
  exact (Primrec.list_foldr Primrec.id (Primrec.const 0) hop).of_eq fun _ ↦ rfl

private lemma sum_range_two_pow_lt (M : ℕ) : (∑ k ∈ Finset.range M, 2 ^ k) < 2 ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega

private lemma sum_subset_range_two_pow_lt {s : Finset ℕ} {M : ℕ} (hs : s ⊆ Finset.range M) :
    (∑ k ∈ s, 2 ^ k) < 2 ^ M :=
  (Finset.sum_le_sum_of_subset hs).trans_lt (sum_range_two_pow_lt M)

private lemma natAbs_natCast_sub_le {i R : ℕ} (hi : i < 2 * R + 1) :
    ((i : ℤ) - (R : ℤ)).natAbs ≤ R := by
  omega

private lemma toNat_add_lt_double_succ {z : ℤ} {R : ℕ} (hz : z.natAbs ≤ R) :
    (z + (R : ℤ)).toNat < 2 * R + 1 ∧ (((z + (R : ℤ)).toNat : ℤ) - (R : ℤ)) = z := by
  omega

private def ballBit (S mask : ℕ) (z : ℤ × ℤ) : Bool :=
  mask.testBit ((z.1 + (S : ℤ)).toNat * (2 * S + 1) + (z.2 + (S : ℤ)).toNat)

private def ballEquationHolds (inp : PlanarConvolutionInput) (R mask : ℕ) : Prop :=
  let S := R + fRadius inp.fList
  ∀ i ∈ List.range (2 * R + 1), ∀ j ∈ List.range (2 * R + 1),
    let x : ℤ × ℤ := ((i : ℤ) - (R : ℤ), (j : ℤ) - (R : ℤ))
    (inp.fList.map fun p ↦ p.2 * if ballBit S mask (x - p.1) then (1 : ℤ) else 0).sum =
      inp.evalPeriodic x

private lemma not_hasPlanarIndicatorConvEq_iff (inp : PlanarConvolutionInput) :
    ¬ HasPlanarIndicatorConvEq inp.evalFinsupp inp.evalPeriodic ↔
      ∃ R : ℕ,
        ∀ mask < 2 ^ ((2 * (R + fRadius inp.fList) + 1) * (2 * (R + fRadius inp.fList) + 1)),
          ¬ ballEquationHolds inp R mask := by
  rw [exists_indicator_conv_eq_iff_forall_ball, not_forall]
  refine exists_congr fun R ↦ ?_
  set S : ℕ := R + fRadius inp.fList
  have hiff :
      (∃ B : ℤ × ℤ → Bool, ∀ x : ℤ × ℤ, x.1.natAbs ≤ R → x.2.natAbs ≤ R →
        (∑ y ∈ inp.evalFinsupp.support,
          inp.evalFinsupp y * if B (x - y) then (1 : ℤ) else 0) = inp.evalPeriodic x) ↔
      ∃ mask < 2 ^ ((2 * S + 1) * (2 * S + 1)), ballEquationHolds inp R mask := by
    constructor
    · rintro ⟨B, hB⟩
      let active : Finset ℕ :=
        (Finset.range ((2 * S + 1) * (2 * S + 1))).filter fun k ↦
          B (((k / (2 * S + 1) : ℕ) : ℤ) - (S : ℤ),
            ((k % (2 * S + 1) : ℕ) : ℤ) - (S : ℤ)) = true
      let mask : ℕ := ∑ k ∈ active, 2 ^ k
      refine ⟨mask, sum_subset_range_two_pow_lt (Finset.filter_subset _ _), fun i hi j hj ↦ ?_⟩
      rw [List.mem_range] at hi hj
      let x : ℤ × ℤ := ((i : ℤ) - (R : ℤ), (j : ℤ) - (R : ℤ))
      have hx1 : x.1.natAbs ≤ R := natAbs_natCast_sub_le hi
      have hx2 : x.2.natAbs ≤ R := natAbs_natCast_sub_le hj
      have hBx := hB x hx1 hx2
      rw [PlanarConvolutionInput.evalFinsupp_def] at hBx
      change (∑ y ∈ (evalFinsuppList inp.fList).support,
        evalFinsuppList inp.fList y * if B (x - y) then (1 : ℤ) else 0) = inp.evalPeriodic x
        at hBx
      rw [sum_evalFinsuppList_mul] at hBx
      refine Eq.trans ?_ hBx
      congr 1
      refine List.map_congr_left fun p hp ↦ ?_
      have hrad := le_fRadius_of_mem hp
      have hz1 : (x - p.1).1.natAbs ≤ S := by
        dsimp only [S]
        have hsub1 : (x - p.1).1 = x.1 - p.1.1 := rfl
        omega
      have hz2 : (x - p.1).2.natAbs ≤ S := by
        dsimp only [S]
        have hsub2 : (x - p.1).2 = x.2 - p.1.2 := rfl
        omega
      obtain ⟨ha_lt, ha_eq⟩ := toNat_add_lt_double_succ hz1
      obtain ⟨hb_lt, hb_eq⟩ := toNat_add_lt_double_succ hz2
      set a := ((x - p.1).1 + (S : ℤ)).toNat
      set b := ((x - p.1).2 + (S : ℤ)).toNat
      have hk_lt : a * (2 * S + 1) + b < (2 * S + 1) * (2 * S + 1) := by
        calc
          a * (2 * S + 1) + b < a * (2 * S + 1) + (2 * S + 1) := Nat.add_lt_add_left hb_lt _
          _ = (a + 1) * (2 * S + 1) := (Nat.succ_mul a (2 * S + 1)).symm
          _ ≤ (2 * S + 1) * (2 * S + 1) := Nat.mul_le_mul_right _ ha_lt
      have hk_div : (a * (2 * S + 1) + b) / (2 * S + 1) = a := by
        rw [add_comm (a * (2 * S + 1)) b, mul_comm a (2 * S + 1),
          Nat.add_mul_div_left b a (Nat.succ_pos _), Nat.div_eq_of_lt hb_lt, zero_add]
      have hk_mod : (a * (2 * S + 1) + b) % (2 * S + 1) = b := by
        rw [mul_comm a (2 * S + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hb_lt]
      have hbit : ballBit S mask (x - p.1) = B (x - p.1) := by
        dsimp only [ballBit, mask]
        change mask.testBit (a * (2 * S + 1) + b) = B (x - p.1)
        rw [Nat.testBit_sum_two_pow]
        simp only [active, Finset.mem_filter, Finset.mem_range, hk_lt, true_and, hk_div, hk_mod,
          ha_eq, hb_eq, Prod.mk.eta]
        cases B (x - p.1) <;> simp
      change p.2 * (if ballBit S mask (x - p.1) = true then 1 else 0) =
        p.2 * (if B (x - p.1) = true then 1 else 0)
      rw [hbit]
    · rintro ⟨mask, _, hmask⟩
      refine ⟨ballBit S mask, fun x hx1 hx2 ↦ ?_⟩
      obtain ⟨hi_lt, hi_eq⟩ := toNat_add_lt_double_succ hx1
      obtain ⟨hj_lt, hj_eq⟩ := toNat_add_lt_double_succ hx2
      have hball := hmask _ (List.mem_range.mpr hi_lt) _ (List.mem_range.mpr hj_lt)
      have hx_eq :
          ((((x.1 + (R : ℤ)).toNat : ℤ) - (R : ℤ)),
            (((x.2 + (R : ℤ)).toNat : ℤ) - (R : ℤ))) = x :=
        Prod.ext hi_eq hj_eq
      dsimp only at hball
      rw [hx_eq] at hball
      rw [PlanarConvolutionInput.evalFinsupp_def]
      change (∑ y ∈ (evalFinsuppList inp.fList).support,
        evalFinsuppList inp.fList y * if ballBit S mask (x - y) then (1 : ℤ) else 0) =
          inp.evalPeriodic x
      rw [sum_evalFinsuppList_mul]
      exact hball
  simpa only [not_exists, not_and] using not_congr hiff

private lemma computable_ballBit {α : Type*} [Primcodable α] {S mask : α → ℕ} {z : α → ℤ × ℤ}
    (hS : Computable S) (hmask : Computable mask) (hz : Computable z) :
    Computable fun a ↦ ballBit (S a) (mask a) (z a) := by
  have hi : Computable fun a ↦ ((z a).1 + ((S a : ℕ) : ℤ)).toNat :=
    primrec_int_toNat.to_comp.comp
      (Computable.add (Computable.fst.comp hz) (Computability.primrec_int_ofNat.to_comp.comp hS))
  have hj : Computable fun a ↦ ((z a).2 + ((S a : ℕ) : ℤ)).toNat :=
    primrec_int_toNat.to_comp.comp
      (Computable.add (Computable.snd.comp hz) (Computability.primrec_int_ofNat.to_comp.comp hS))
  have hwidth : Computable fun a ↦ 2 * S a + 1 :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) hS) (Computable.const 1)
  have hidx : Computable fun a ↦
      ((z a).1 + ((S a : ℕ) : ℤ)).toNat * (2 * S a + 1) + ((z a).2 + ((S a : ℕ) : ℤ)).toNat :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp hi hwidth) hj
  exact (Primrec.nat_testBit.to_comp.comp hmask hidx).of_eq fun _ ↦ rfl

private lemma computablePred_ballEquationHolds :
    ComputablePred fun p : (PlanarConvolutionInput × ℕ) × ℕ ↦
      ballEquationHolds p.1.1 p.1.2 p.2 := by
  let Sfn : PlanarConvolutionInput × ℕ → ℕ := fun p ↦ p.2 + fRadius p.1.fList
  have hSfn : Computable Sfn :=
    Primrec.nat_add.to_comp.comp Computable.snd
      (primrec_fRadius.to_comp.comp (primrec_planarInput_fList.to_comp.comp Computable.fst))
  let Q := (((PlanarConvolutionInput × ℕ) × ℕ) × ℕ) × ℕ
  let body : Q → Prop := fun q ↦
    let inp := q.1.1.1.1
    let R := q.1.1.1.2
    let mask := q.1.1.2
    let i := q.1.2
    let j := q.2
    let S := Sfn (inp, R)
    let x : ℤ × ℤ := ((i : ℤ) - (R : ℤ), (j : ℤ) - (R : ℤ))
    (inp.fList.map fun p ↦ p.2 * if ballBit S mask (x - p.1) then (1 : ℤ) else 0).sum =
      inp.evalPeriodic x
  have hx : Computable fun q : Q ↦
      ((q.1.2 : ℤ) - (q.1.1.1.2 : ℤ), (q.2 : ℤ) - (q.1.1.1.2 : ℤ)) :=
    (Computable.sub
      (Computability.primrec_int_ofNat.to_comp.comp (Computable.snd.comp Computable.fst))
      (Computability.primrec_int_ofNat.to_comp.comp
        (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))))).pair
    (Computable.sub
      (Computability.primrec_int_ofNat.to_comp.comp Computable.snd)
      (Computability.primrec_int_ofNat.to_comp.comp
        (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))))
  have hterm : Computable₂ fun (q : Q) (p : (ℤ × ℤ) × ℤ) ↦
      p.2 * if ballBit (Sfn q.1.1.1) q.1.1.2 (
        ((q.1.2 : ℤ) - (q.1.1.1.2 : ℤ), (q.2 : ℤ) - (q.1.1.1.2 : ℤ)) - p.1)
        then (1 : ℤ) else 0 := by
    refine Computable₂.mk ?_
    have hf : Computable (Prod.fst : Q × ((ℤ × ℤ) × ℤ) → Q) := Computable.fst
    have hs : Computable (Prod.snd : Q × ((ℤ × ℤ) × ℤ) → (ℤ × ℤ) × ℤ) := Computable.snd
    have hbit := computable_ballBit
      (hSfn.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp hf))))
      (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp hf)))
      (Computable.sub (hx.comp hf) (Computable.fst.comp hs))
    have hite : Computable fun a : Q × ((ℤ × ℤ) × ℤ) ↦
        if ballBit (Sfn a.1.1.1.1) a.1.1.1.2
          (((a.1.1.2 : ℤ) - (a.1.1.1.1.2 : ℤ), (a.1.2 : ℤ) - (a.1.1.1.1.2 : ℤ)) - a.2.1)
          then (1 : ℤ) else 0 :=
      (Computable.cond hbit (Computable.const (1 : ℤ)) (Computable.const (0 : ℤ))).of_eq
        fun a ↦ by
          cases ballBit (Sfn a.1.1.1.1) a.1.1.1.2
            (((a.1.1.2 : ℤ) - (a.1.1.1.1.2 : ℤ), (a.1.2 : ℤ) - (a.1.1.1.1.2 : ℤ)) - a.2.1) <;>
            rfl
    exact Computable.mul (Computable.snd.comp hs) hite
  have hlhs : Computable fun q : Q ↦
      (q.1.1.1.1.fList.map fun p ↦ p.2 * if ballBit (Sfn q.1.1.1) q.1.1.2 (
        ((q.1.2 : ℤ) - (q.1.1.1.2 : ℤ), (q.2 : ℤ) - (q.1.1.1.2 : ℤ)) - p.1)
        then (1 : ℤ) else 0).sum :=
    Computable.list_sum
      (Computable.list_map
        (primrec_planarInput_fList.to_comp.comp
          (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))))
        hterm)
  have hrhs : Computable fun q : Q ↦
      q.1.1.1.1.evalPeriodic ((q.1.2 : ℤ) - (q.1.1.1.2 : ℤ), (q.2 : ℤ) - (q.1.1.1.2 : ℤ)) :=
    computable₂_evalPeriodic.comp
      (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))) hx
  have hbody : ComputablePred body := hlhs.computablePred_eq hrhs
  have hinner : ComputablePred fun q : ((PlanarConvolutionInput × ℕ) × ℕ) × ℕ ↦
      ∀ j ∈ List.range (2 * q.1.1.2 + 1), body (q, j) :=
    ComputablePred.forall_mem_list
      (Primrec.list_range.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 2)
            (Computable.snd.comp (Computable.fst.comp Computable.fst)))
          (Computable.const 1)))
      hbody
  exact ComputablePred.forall_mem_list
    (Primrec.list_range.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) (Computable.snd.comp Computable.fst))
        (Computable.const 1)))
    hinner

/-- **Wang's unsolvability semi-decidability theorem**: the set of `PlanarConvolutionInput`
instances admitting no $\{0, 1\}$-indicator solution is recursively enumerable. -/
theorem rePred_not_exists_indicator_conv_eq :
    REPred fun inp : PlanarConvolutionInput ↦
      ¬ HasPlanarIndicatorConvEq inp.evalFinsupp inp.evalPeriodic := by
  have hbound : Computable fun p : PlanarConvolutionInput × ℕ ↦
      2 ^ ((2 * (p.2 + fRadius p.1.fList) + 1) * (2 * (p.2 + fRadius p.1.fList) + 1)) := by
    have hside : Computable fun p : PlanarConvolutionInput × ℕ ↦
        2 * (p.2 + fRadius p.1.fList) + 1 :=
      Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2)
          (Primrec.nat_add.to_comp.comp Computable.snd
            (primrec_fRadius.to_comp.comp (primrec_planarInput_fList.to_comp.comp Computable.fst))))
        (Computable.const 1)
    exact Primrec.nat_pow.to_comp.comp (Computable.const 2)
      (Primrec.nat_mul.to_comp.comp hside hside)
  have hforall : ComputablePred fun p : PlanarConvolutionInput × ℕ ↦
      ∀ mask ∈ List.range
          (2 ^ ((2 * (p.2 + fRadius p.1.fList) + 1) * (2 * (p.2 + fRadius p.1.fList) + 1))),
        ¬ ballEquationHolds p.1 p.2 mask :=
    ComputablePred.forall_mem_list (Primrec.list_range.to_comp.comp hbound)
      computablePred_ballEquationHolds.not
  have hre : REPred fun inp : PlanarConvolutionInput ↦ ∃ R : ℕ,
      ∀ mask < 2 ^ ((2 * (R + fRadius inp.fList) + 1) * (2 * (R + fRadius inp.fList) + 1)),
        ¬ ballEquationHolds inp R mask :=
    (hforall.of_eq fun p ↦ by simp only [List.mem_range]).rePred_exists
  exact hre.of_eq fun inp ↦ (not_hasPlanarIndicatorConvEq_iff inp).symm

private def periodicBit (P mask : ℕ) (z : ℤ × ℤ) : Bool :=
  mask.testBit ((z.1 % (P : ℤ)).toNat * P + (z.2 % (P : ℤ)).toNat)

private def periodicBallEquationHolds (inp : PlanarConvolutionInput) (P mask : ℕ) : Prop :=
  ∀ i ∈ List.range P, ∀ j ∈ List.range P,
    let x : ℤ × ℤ := ((i : ℤ), (j : ℤ))
    (inp.fList.map fun p ↦ p.2 * if periodicBit P mask (x - p.1) then (1 : ℤ) else 0).sum =
      inp.evalPeriodic x

private lemma periodicBit_add_zsmul {P mask : ℕ} (z u : ℤ × ℤ) :
    periodicBit P mask (z + (P : ℤ) • u) = periodicBit P mask z := by
  simp only [periodicBit, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [mul_comm (P : ℤ) u.1, mul_comm (P : ℤ) u.2, Int.add_mul_emod_self_right,
    Int.add_mul_emod_self_right]

private lemma hasPeriodicPlanarIndicatorConvEq_iff_exists_mask (inp : PlanarConvolutionInput) :
    HasPeriodicPlanarIndicatorConvEq inp.evalFinsupp inp.evalPeriodic ↔
      ∃ p : ℕ × ℕ,
        let P := (p.1 + 1) * (inp.q : ℕ)
        p.2 < 2 ^ (P * P) ∧ periodicBallEquationHolds inp P p.2 := by
  classical
  rw [hasPeriodicPlanarIndicatorConvEq_iff]
  constructor
  · rintro ⟨A, hAper, hAeq⟩
    rw [isLatticePeriodicSet_iff] at hAper
    rcases hAper with ⟨Γ, hΓ, hper⟩
    obtain ⟨m, hm_pos, hm⟩ := exists_pos_zsmul_mem_of_finiteIndex hΓ
    set k : ℕ := m - 1
    have hk_eq : k + 1 = m := Nat.sub_add_cancel hm_pos
    set P : ℕ := (k + 1) * (inp.q : ℕ)
    have hP_pos : 0 < P := Nat.mul_pos (Nat.succ_pos k) inp.q.pos
    have hP_posZ : (0 : ℤ) < (P : ℤ) := Int.natCast_pos.mpr hP_pos
    have hP_mem : ∀ z : ℤ × ℤ, (P : ℤ) • z ∈ Γ := fun z ↦ by
      have hPm : P = m * (inp.q : ℕ) := by simp [P, hk_eq]
      rw [hPm, Nat.cast_mul, mul_smul]
      exact hm ((inp.q : ℤ) • z)
    let active : Finset ℕ :=
      (Finset.range (P * P)).filter fun idx ↦
        (((idx / P : ℕ) : ℤ), ((idx % P : ℕ) : ℤ)) ∈ A
    let mask : ℕ := ∑ idx ∈ active, 2 ^ idx
    refine ⟨(k, mask), sum_subset_range_two_pow_lt (Finset.filter_subset _ _), fun i hi j hj ↦ ?_⟩
    rw [List.mem_range] at hi hj
    let x : ℤ × ℤ := ((i : ℤ), (j : ℤ))
    have hx := hAeq x
    rw [PlanarConvolutionInput.evalFinsupp_def] at hx
    change (∑ y ∈ (evalFinsuppList inp.fList).support,
      evalFinsuppList inp.fList y * A.indicator (1 : ℤ × ℤ → ℤ) (x - y)) = inp.evalPeriodic x
      at hx
    rw [sum_evalFinsuppList_mul] at hx
    refine Eq.trans ?_ hx
    congr 1
    refine List.map_congr_left fun p _ ↦ ?_
    have hbit_eq : (if periodicBit P mask (x - p.1) then (1 : ℤ) else 0) =
        A.indicator (1 : ℤ × ℤ → ℤ) (x - p.1) := by
      set z : ℤ × ℤ := x - p.1
      set a : ℕ := (z.1 % (P : ℤ)).toNat
      set b : ℕ := (z.2 % (P : ℤ)).toNat
      have ha_cast : (a : ℤ) = z.1 % (P : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg z.1 hP_posZ.ne')
      have hb_cast : (b : ℤ) = z.2 % (P : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg z.2 hP_posZ.ne')
      have ha_lt : a < P := by
        have h := Int.emod_lt_of_pos z.1 hP_posZ
        omega
      have hb_lt : b < P := by
        have h := Int.emod_lt_of_pos z.2 hP_posZ
        omega
      have hidx_lt : a * P + b < P * P := by
        calc
          a * P + b < a * P + P := Nat.add_lt_add_left hb_lt _
          _ = (a + 1) * P := (Nat.succ_mul a P).symm
          _ ≤ P * P := Nat.mul_le_mul_right P ha_lt
      have hidx_div : (a * P + b) / P = a := by
        rw [add_comm (a * P) b, mul_comm a P, Nat.add_mul_div_left b a hP_pos,
          Nat.div_eq_of_lt hb_lt, zero_add]
      have hidx_mod : (a * P + b) % P = b := by
        rw [mul_comm a P, Nat.mul_add_mod, Nat.mod_eq_of_lt hb_lt]
      have hz_eq : z = ((a : ℤ), (b : ℤ)) + (P : ℤ) • (z.1 / (P : ℤ), z.2 / (P : ℤ)) := by
        ext
        · have h := Int.emod_add_mul_ediv z.1 (P : ℤ)
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          omega
        · have h := Int.emod_add_mul_ediv z.2 (P : ℤ)
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          omega
      have hmem_iff : z ∈ A ↔ ((a : ℤ), (b : ℤ)) ∈ A := by
        rw [hz_eq]
        exact hper ((a : ℤ), (b : ℤ)) _ (hP_mem _)
      have hbit_mem : periodicBit P mask z = decide (((a : ℤ), (b : ℤ)) ∈ A) := by
        dsimp only [periodicBit, mask]
        change mask.testBit (a * P + b) = decide (((a : ℤ), (b : ℤ)) ∈ A)
        rw [Nat.testBit_sum_two_pow]
        simp only [active, Finset.mem_filter, Finset.mem_range, hidx_lt, true_and, hidx_div,
          hidx_mod]
      rw [hbit_mem]
      by_cases hzA : z ∈ A
      · have habA : ((a : ℤ), (b : ℤ)) ∈ A := hmem_iff.mp hzA
        simp [hzA, habA]
      · have habA : ((a : ℤ), (b : ℤ)) ∉ A := mt hmem_iff.mpr hzA
        simp [hzA, habA]
    rw [hbit_eq]
  · rintro ⟨⟨k, mask⟩, _, hmask⟩
    set P : ℕ := (k + 1) * (inp.q : ℕ)
    have hP_pos : 0 < P := Nat.mul_pos (Nat.succ_pos k) inp.q.pos
    have hP_posZ : (0 : ℤ) < (P : ℤ) := Int.natCast_pos.mpr hP_pos
    let A : Set (ℤ × ℤ) := {z : ℤ × ℤ | periodicBit P mask z = true}
    refine ⟨A, ?_, fun x ↦ ?_⟩
    · rw [isLatticePeriodicSet_iff]
      refine ⟨(AddSubgroup.zmultiples (P : ℤ)).prod (AddSubgroup.zmultiples (P : ℤ)),
        squareLattice_finiteIndex hP_pos, fun z γ hγ ↦ ?_⟩
      rw [AddSubgroup.mem_prod, AddSubgroup.mem_zmultiples_iff, AddSubgroup.mem_zmultiples_iff]
        at hγ
      rcases hγ with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      rw [zsmul_eq_mul, Int.cast_id] at ha hb
      have hγ_eq : γ = (P : ℤ) • (a, b) := by
        ext <;> simp [ha, hb, mul_comm]
      simp only [A, Set.mem_ofPred_eq, hγ_eq, periodicBit_add_zsmul]
    · set i : ℕ := (x.1 % (P : ℤ)).toNat
      set j : ℕ := (x.2 % (P : ℤ)).toNat
      have hi_cast : (i : ℤ) = x.1 % (P : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg x.1 hP_posZ.ne')
      have hj_cast : (j : ℤ) = x.2 % (P : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg x.2 hP_posZ.ne')
      have hi_lt : i < P := by
        have h := Int.emod_lt_of_pos x.1 hP_posZ
        omega
      have hj_lt : j < P := by
        have h := Int.emod_lt_of_pos x.2 hP_posZ
        omega
      let x₀ : ℤ × ℤ := ((i : ℤ), (j : ℤ))
      let u : ℤ × ℤ := (x.1 / (P : ℤ), x.2 / (P : ℤ))
      have hx_eq : x = x₀ + (P : ℤ) • u := by
        ext
        · have h := Int.emod_add_mul_ediv x.1 (P : ℤ)
          simp only [x₀, u, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          omega
        · have h := Int.emod_add_mul_ediv x.2 (P : ℤ)
          simp only [x₀, u, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          omega
      have hball := hmask i (List.mem_range.mpr hi_lt) j (List.mem_range.mpr hj_lt)
      have hleft :
          (∑ y ∈ inp.evalFinsupp.support,
            inp.evalFinsupp y * A.indicator (1 : ℤ × ℤ → ℤ) (x - y)) =
          (inp.fList.map fun p ↦
            p.2 * if periodicBit P mask (x₀ - p.1) then (1 : ℤ) else 0).sum := by
        rw [PlanarConvolutionInput.evalFinsupp_def]
        change (∑ y ∈ (evalFinsuppList inp.fList).support,
          evalFinsuppList inp.fList y * A.indicator (1 : ℤ × ℤ → ℤ) (x - y)) = _
        rw [sum_evalFinsuppList_mul]
        congr 1
        refine List.map_congr_left fun p _ ↦ ?_
        have hsub_eq : x - p.1 = (x₀ - p.1) + (P : ℤ) • u := by
          rw [hx_eq, add_sub_right_comm]
        have hbit : periodicBit P mask (x - p.1) = periodicBit P mask (x₀ - p.1) := by
          rw [hsub_eq, periodicBit_add_zsmul]
        by_cases hp : periodicBit P mask (x₀ - p.1) = true
        · have hmem : x - p.1 ∈ A := by simp [A, hbit, hp]
          rw [Set.indicator_of_mem hmem, Pi.one_apply, hp]
          simp
        · have hmem : x - p.1 ∉ A := by simp [A, hbit, hp]
          rw [Set.indicator_of_notMem hmem, Bool.eq_false_iff.mpr hp]
          simp
      have hright : inp.evalPeriodic x = inp.evalPeriodic x₀ := by
        have hPu : (P : ℤ) • u = (inp.q : ℤ) • ((k + 1 : ℤ) • u) := by
          simp only [P, Nat.cast_mul, Nat.cast_add, Nat.cast_one, smul_smul, mul_comm]
        rw [hx_eq, hPu, inp.evalPeriodic_add_zsmul]
      rw [hleft, hright]
      exact hball

private lemma computable_periodicBit {α : Type*} [Primcodable α] {P mask : α → ℕ} {z : α → ℤ × ℤ}
    (hP : Computable P) (hmask : Computable mask) (hz : Computable z) :
    Computable fun a ↦ periodicBit (P a) (mask a) (z a) := by
  have hx1 : Computable fun a ↦ intEmodToNat (z a).1 (P a) :=
    primrec₂_intEmodToNat.to_comp.comp (Computable.fst.comp hz) hP
  have hx2 : Computable fun a ↦ intEmodToNat (z a).2 (P a) :=
    primrec₂_intEmodToNat.to_comp.comp (Computable.snd.comp hz) hP
  have hidx : Computable fun a ↦
      ((z a).1 % (P a : ℤ)).toNat * P a + ((z a).2 % (P a : ℤ)).toNat :=
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp hx1 hP) hx2).of_eq fun _ ↦ rfl
  exact (Primrec.nat_testBit.to_comp.comp hmask hidx).of_eq fun _ ↦ rfl

private lemma computablePred_periodicBallEquationHolds :
    ComputablePred fun q : PlanarConvolutionInput × (ℕ × ℕ) ↦
      periodicBallEquationHolds q.1 ((q.2.1 + 1) * (q.1.q : ℕ)) q.2.2 := by
  let Pfn : PlanarConvolutionInput × (ℕ × ℕ) → ℕ := fun q ↦ (q.2.1 + 1) * (q.1.q : ℕ)
  have hPfn : Computable Pfn :=
    Primrec.nat_mul.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.const 1))
      (primrec_planarInput_q_val.to_comp.comp Computable.fst)
  let R := ((PlanarConvolutionInput × (ℕ × ℕ)) × ℕ) × ℕ
  let body : R → Prop := fun r ↦
    let q := r.1.1
    let P := Pfn q
    let mask := q.2.2
    let x : ℤ × ℤ := ((r.1.2 : ℤ), (r.2 : ℤ))
    (q.1.fList.map fun p ↦ p.2 * if periodicBit P mask (x - p.1) then (1 : ℤ) else 0).sum =
      q.1.evalPeriodic x
  have hx : Computable fun r : R ↦ ((r.1.2 : ℤ), (r.2 : ℤ)) :=
    (Computability.primrec_int_ofNat.to_comp.comp (Computable.snd.comp Computable.fst)).pair
      (Computability.primrec_int_ofNat.to_comp.comp Computable.snd)
  have hterm : Computable₂ fun (r : R) (p : (ℤ × ℤ) × ℤ) ↦
      p.2 * if periodicBit (Pfn r.1.1) r.1.1.2.2 (((r.1.2 : ℤ), (r.2 : ℤ)) - p.1)
        then (1 : ℤ) else 0 := by
    refine Computable₂.mk ?_
    have hf : Computable (Prod.fst : R × ((ℤ × ℤ) × ℤ) → R) := Computable.fst
    have hs : Computable (Prod.snd : R × ((ℤ × ℤ) × ℤ) → (ℤ × ℤ) × ℤ) := Computable.snd
    have hbit := computable_periodicBit
      (hPfn.comp (Computable.fst.comp (Computable.fst.comp hf)))
      (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp hf))))
      (Computable.sub (hx.comp hf) (Computable.fst.comp hs))
    have hite : Computable fun a : R × ((ℤ × ℤ) × ℤ) ↦
        if periodicBit (Pfn a.1.1.1) a.1.1.1.2.2 (((a.1.1.2 : ℤ), (a.1.2 : ℤ)) - a.2.1)
          then (1 : ℤ) else 0 :=
      (Computable.cond hbit (Computable.const (1 : ℤ)) (Computable.const (0 : ℤ))).of_eq
        fun a ↦ by
          cases periodicBit (Pfn a.1.1.1) a.1.1.1.2.2 (((a.1.1.2 : ℤ), (a.1.2 : ℤ)) - a.2.1) <;>
            rfl
    exact Computable.mul (Computable.snd.comp hs) hite
  have hlhs : Computable fun r : R ↦
      (r.1.1.1.fList.map fun p ↦ p.2 * if periodicBit (Pfn r.1.1) r.1.1.2.2
        (((r.1.2 : ℤ), (r.2 : ℤ)) - p.1) then (1 : ℤ) else 0).sum :=
    Computable.list_sum
      (Computable.list_map
        (primrec_planarInput_fList.to_comp.comp
          (Computable.fst.comp (Computable.fst.comp Computable.fst)))
        hterm)
  have hrhs : Computable fun r : R ↦
      r.1.1.1.evalPeriodic ((r.1.2 : ℤ), (r.2 : ℤ)) :=
    computable₂_evalPeriodic.comp
      (Computable.fst.comp (Computable.fst.comp Computable.fst)) hx
  have hbody : ComputablePred body := hlhs.computablePred_eq hrhs
  have hinner : ComputablePred fun r : (PlanarConvolutionInput × (ℕ × ℕ)) × ℕ ↦
      ∀ j ∈ List.range (Pfn r.1), body (r, j) :=
    ComputablePred.forall_mem_list
      (Primrec.list_range.to_comp.comp (hPfn.comp Computable.fst)) hbody
  exact ComputablePred.forall_mem_list (Primrec.list_range.to_comp.comp hPfn) hinner

/-- The set of `PlanarConvolutionInput` instances admitting a lattice-periodic
$\{0, 1\}$-indicator solution is recursively enumerable. -/
theorem rePred_exists_periodic_indicator_conv_eq :
    REPred fun inp : PlanarConvolutionInput ↦
      HasPeriodicPlanarIndicatorConvEq inp.evalFinsupp inp.evalPeriodic := by
  let Pfn : PlanarConvolutionInput × (ℕ × ℕ) → ℕ := fun q ↦ (q.2.1 + 1) * (q.1.q : ℕ)
  have hPfn : Computable Pfn :=
    Primrec.nat_mul.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.const 1))
      (primrec_planarInput_q_val.to_comp.comp Computable.fst)
  have hlt : ComputablePred fun q : PlanarConvolutionInput × (ℕ × ℕ) ↦
      q.2.2 < 2 ^ (Pfn q * Pfn q) := by
    have hpow : Computable fun q : PlanarConvolutionInput × (ℕ × ℕ) ↦ 2 ^ (Pfn q * Pfn q) :=
      Primrec.nat_pow.to_comp.comp (Computable.const 2) (Primrec.nat_mul.to_comp.comp hPfn hPfn)
    exact (Primrec.nat_lt.decide.to_comp.comp
      (Computable.snd.comp Computable.snd) hpow).computablePred.of_eq fun _ ↦ by simp
  have hcomp : ComputablePred fun q : PlanarConvolutionInput × (ℕ × ℕ) ↦
      q.2.2 < 2 ^ (Pfn q * Pfn q) ∧ periodicBallEquationHolds q.1 (Pfn q) q.2.2 :=
    hlt.and computablePred_periodicBallEquationHolds
  exact (REPred.exists hcomp.to_re).of_eq fun inp ↦
    (hasPeriodicPlanarIndicatorConvEq_iff_exists_mask inp).symm

/-- **Wang's periodicity-implies-decidability theorem**: if every solvable planar
$\{0, 1\}$-indicator convolution instance encoded by `PlanarConvolutionInput` admits a
lattice-periodic solution, then solvability is decidable (`ComputablePred`). -/
theorem computablePred_exists_indicator_conv_eq_of_forall_periodic
    (hper : ∀ inp : PlanarConvolutionInput,
      HasPlanarIndicatorConvEq inp.evalFinsupp inp.evalPeriodic →
      HasPeriodicPlanarIndicatorConvEq inp.evalFinsupp inp.evalPeriodic) :
    ComputablePred fun inp : PlanarConvolutionInput ↦
      HasPlanarIndicatorConvEq inp.evalFinsupp inp.evalPeriodic := by
  refine ComputablePred.computable_iff_re_compl_re'.mpr ⟨?_, rePred_not_exists_indicator_conv_eq⟩
  exact rePred_exists_periodic_indicator_conv_eq.of_eq fun inp ↦
    ⟨fun h ↦ let ⟨A, _, hA⟩ := hasPeriodicPlanarIndicatorConvEq_iff.mp h
        hasPlanarIndicatorConvEq_iff.mpr ⟨A, hA⟩, hper inp⟩

/-! ### Canonical open decidability question and benchmarks -/

/-- Decidability question for bounded integer planar convolution equations: whether there is a
total computable predicate deciding, for each `PlanarConvolutionInput` encoding a finitely
supported kernel $f$ and lattice-periodic target $g$, if $f * a = g$ has a uniformly bounded
integer solution $a : \mathbb{Z}^2 \to \mathbb{Z}$. -/
def PlanarBoundedIntConvDecidableConjecture : Prop :=
  ComputablePred fun inp : PlanarConvolutionInput ↦
    HasBoundedIntConvEq inp.evalFinsupp inp.evalPeriodic

lemma planarBoundedIntConvDecidableConjecture_def :
    PlanarBoundedIntConvDecidableConjecture =
      ComputablePred fun inp : PlanarConvolutionInput ↦
        HasBoundedIntConvEq inp.evalFinsupp inp.evalPeriodic := by
  rfl

@[simp, grind =]
lemma planarBoundedIntConvDecidableConjecture_iff :
    PlanarBoundedIntConvDecidableConjecture ↔
      ComputablePred fun inp : PlanarConvolutionInput ↦
        HasBoundedIntConvEq inp.evalFinsupp inp.evalPeriodic := by
  rfl

/-- Positive benchmark: the two-point kernel $\mathbf{1}_{\{(0,0), (1,0)\}}$ with constant target
$1$ admits the lattice-periodic $\{0, 1\}$-indicator solution $A = 2\mathbb{Z} \times \mathbb{Z}$.
-/
theorem hasPeriodicPlanarIndicatorConvEq_pair_const_one :
    HasPeriodicPlanarIndicatorConvEq
      (Finsupp.indicator ({((0 : ℤ), (0 : ℤ)), (1, 0)} : Finset (ℤ × ℤ)) fun _ _ ↦ (1 : ℤ))
      (fun _ : ℤ × ℤ ↦ (1 : ℤ)) := by
  classical
  let f : (ℤ × ℤ) →₀ ℤ :=
    Finsupp.indicator ({((0 : ℤ), (0 : ℤ)), (1, 0)} : Finset (ℤ × ℤ)) fun _ _ ↦ (1 : ℤ)
  let A : Set (ℤ × ℤ) := {x : ℤ × ℤ | (2 : ℤ) ∣ x.1}
  rw [hasPeriodicPlanarIndicatorConvEq_iff]
  refine ⟨A, ?_, fun x ↦ ?_⟩
  · rw [isLatticePeriodicSet_iff]
    have h2 : (AddSubgroup.zmultiples (2 : ℤ)).FiniteIndex :=
      zmultiples_finiteIndex_of_pos (by decide : 0 < 2)
    refine ⟨(AddSubgroup.zmultiples (2 : ℤ)).prod ⊤, inferInstance, fun z γ hγ ↦ ?_⟩
    rw [AddSubgroup.mem_prod, AddSubgroup.mem_zmultiples_iff] at hγ
    rcases hγ with ⟨⟨k, hk⟩, _⟩
    rw [zsmul_eq_mul] at hk
    simp only [A, Set.mem_ofPred_eq, Prod.fst_add, ← hk]
    exact ⟨fun h ↦ (Int.dvd_add_left (dvd_mul_left 2 k)).mp h,
      fun h ↦ Int.dvd_add h (dvd_mul_left 2 k)⟩
  · have hsupp : f.support = ({((0 : ℤ), (0 : ℤ)), (1, 0)} : Finset (ℤ × ℤ)) := by
      ext y
      simp only [f, Finsupp.mem_support_iff, Finsupp.indicator_apply, Finset.mem_insert,
        Finset.mem_singleton]
      split_ifs with h <;> simp [h]
    have h00 : f (0, 0) = 1 := by simp [f]
    have h10 : f (1, 0) = 1 := by simp [f]
    have hne : ((0 : ℤ), (0 : ℤ)) ≠ (1, 0) := by decide
    rw [hsupp, Finset.sum_pair hne, h00, h10, one_mul, one_mul]
    rcases Int.even_or_odd' x.1 with ⟨k, hx1 | hx1⟩
    · have h0 : x - (0, 0) ∈ A := by simp [A, hx1]
      have h1 : x - (1, 0) ∉ A := by
        simp only [A, Set.mem_ofPred_eq, Prod.fst_sub, hx1]
        omega
      simp [h0, h1]
    · have h0 : x - (0, 0) ∉ A := by
        simp only [A, Set.mem_ofPred_eq, Prod.fst_sub, sub_zero, hx1]
        omega
      have h1 : x - (1, 0) ∈ A := by
        simp only [A, Set.mem_ofPred_eq, Prod.fst_sub, hx1]
        exact ⟨k, by omega⟩
      simp [h0, h1]

/-- Negative benchmark: the zero kernel $f = 0$ with constant target $1$ admits no
$\{0, 1\}$-indicator solution on $\mathbb{Z}^2$. -/
theorem not_hasPlanarIndicatorConvEq_zero_const_one :
    ¬ HasPlanarIndicatorConvEq (0 : (ℤ × ℤ) →₀ ℤ) (fun _ : ℤ × ℤ ↦ (1 : ℤ)) := by
  rw [hasPlanarIndicatorConvEq_iff]
  rintro ⟨A, hA⟩
  have h0 := hA (0, 0)
  simp at h0

end AddCommGroup
