module

public import PaperLib.KnotTheory.JonesPolynomial.Basic

/-!
# Tower Factorization, Connected Sums, and Disjoint Unions

This module develops shifted strand embeddings on the Temperley–Lieb tower, proves multiplicative
factorization of abstract unnormalized Markov traces across shared-strand and disjoint-strand
products over arbitrary commutative semirings without division, and establishes the mirror,
component-count, knot-predicate, Jones trace, and closed-braid Jones polynomial formulas for
connected sums and disjoint unions of Markov braids and braid words.

## Main declarations

- `TauCeti.TemperleyLieb.castAdd`, `TauCeti.TemperleyLieb.natAdd`: bottom-strand and top-strand
  $R$-algebra embeddings $\mathrm{TL}_{n+1}(R, \delta) \to \mathrm{TL}_{n+m+1}(R, \delta)$ and
  $\mathrm{TL}_{m+1}(R, \delta) \to \mathrm{TL}_{n+m+1}(R, \delta)$ over a commutative semiring $R$,
  together with `TauCeti.TemperleyLieb.castAdd_def`, `TauCeti.TemperleyLieb.castAdd_e`,
  `TauCeti.TemperleyLieb.castAdd_zero`, `TauCeti.TemperleyLieb.castAdd_one`,
  `TauCeti.TemperleyLieb.castAdd_succ`, `TauCeti.TemperleyLieb.natAdd_def`,
  `TauCeti.TemperleyLieb.natAdd_e`, `TauCeti.TemperleyLieb.natAdd_zero`,
  `TauCeti.TemperleyLieb.natAdd_strandIncl`, and
  `TauCeti.TemperleyLieb.commute_castAdd_natAdd_succ`.
- `TauCeti.TemperleyLieb.IsMarkovTrace.mul_map_castAdd_mul_natAdd`,
  `TauCeti.TemperleyLieb.IsMarkovTrace.map_castAdd_succ_mul_natAdd_succ`: division-free
  shared-strand and disjoint-strand factorization of any unnormalized Markov trace over a
  commutative semiring.
- `TauCeti.BraidGroup.exponentSum_castAdd`, `TauCeti.BraidGroup.exponentSum_natAdd`,
  `TauCeti.BraidGroup.permHom_castAdd_castLE`, `TauCeti.BraidGroup.permHom_castAdd_of_lt`,
  `TauCeti.BraidGroup.permHom_natAdd_natAdd`, `TauCeti.BraidGroup.permHom_natAdd_of_lt`,
  `TauCeti.BraidGroup.commute_castAdd_strandIncl_natAdd_succ`,
  `TauCeti.TemperleyLieb.jones_castAdd`, `TauCeti.TemperleyLieb.jones_natAdd`: exponent-sum,
  strand-permutation, commutation, and Jones-representation compatibilities for `BraidGroup.castAdd`
  and `BraidGroup.natAdd`.
- `TauCeti.MarkovBraid.connectedSum`, `TauCeti.MarkovBraid.disjointUnion`: connected sum
  $\beta_1 \# \beta_2$ (sharing middle strand $n$) and disjoint union $\beta_1 \sqcup \beta_2$ (with
  no shared strands) of Markov braids, with `TauCeti.MarkovBraid.connectedSum_def`,
  `TauCeti.MarkovBraid.predStrands_connectedSum`, `TauCeti.MarkovBraid.braid_connectedSum`,
  `TauCeti.MarkovBraid.connectedSum_mk`, `TauCeti.MarkovBraid.disjointUnion_def`,
  `TauCeti.MarkovBraid.predStrands_disjointUnion`, `TauCeti.MarkovBraid.braid_disjointUnion`,
  `TauCeti.MarkovBraid.disjointUnion_mk`, `TauCeti.MarkovBraid.mirror_connectedSum`, and
  `TauCeti.MarkovBraid.mirror_disjointUnion`.
- `TauCeti.MarkovBraid.componentCount_disjointUnion`,
  `TauCeti.MarkovBraid.componentCount_connectedSum_add_one`,
  `TauCeti.MarkovBraid.componentCount_connectedSum_eq_one_iff`,
  `TauCeti.MarkovBraid.isKnot_connectedSum_iff`,
  `TauCeti.MarkovBraid.not_isKnot_disjointUnion`: closure component-count laws
  $c(\beta_1 \sqcup \beta_2) = c(\beta_1) + c(\beta_2)$ and
  $c(\beta_1 \# \beta_2) + 1 = c(\beta_1) + c(\beta_2)$, knot-presentation criterion for connected
  sums, and non-knot property of disjoint unions.
- `TauCeti.MarkovBraid.jonesDelta_mul_jonesTrace_connectedSum`,
  `TauCeti.MarkovBraid.jonesTrace_disjointUnion`: factorization of the writhe-normalized
  Temperley–Lieb Jones trace over any commutative ring.
- `TauCeti.BraidWord.disjointUnion`, `TauCeti.BraidWord.disjointUnion_def`,
  `TauCeti.BraidWord.length_disjointUnion`, `TauCeti.BraidWord.toBraid_disjointUnion`,
  `TauCeti.BraidWord.jonesPolynomial_closure_connectedSum`,
  `TauCeti.BraidWord.jonesPolynomial_closure_disjointUnion`,
  `TauCeti.MarkovBraid.jonesPolynomial_connectedSum`,
  `TauCeti.MarkovBraid.jonesPolynomial_disjointUnion`: disjoint union of braid words and
  multiplicativity of the closed-braid Jones polynomial on braid words and Markov braids in
  $\mathbb{Z}[T, T^{-1}]$.

## Source correspondence

- Section:
  `TauCeti.TemperleyLieb.castAdd`, `TauCeti.TemperleyLieb.natAdd`,
  `TauCeti.MarkovBraid.connectedSum`, `TauCeti.MarkovBraid.disjointUnion`,
  `TauCeti.BraidWord.disjointUnion`.
- Definition:
  `TauCeti.TemperleyLieb.castAdd`, `TauCeti.TemperleyLieb.castAdd_def`,
  `TauCeti.TemperleyLieb.natAdd`, `TauCeti.TemperleyLieb.natAdd_def`,
  `TauCeti.MarkovBraid.connectedSum`, `TauCeti.MarkovBraid.connectedSum_def`,
  `TauCeti.MarkovBraid.disjointUnion`, `TauCeti.MarkovBraid.disjointUnion_def`,
  `TauCeti.MarkovBraid.mirror_connectedSum`, `TauCeti.MarkovBraid.mirror_disjointUnion`,
  `TauCeti.BraidWord.disjointUnion`, `TauCeti.BraidWord.disjointUnion_def`.
- Proposition:
  `TauCeti.TemperleyLieb.IsMarkovTrace.mul_map_castAdd_mul_natAdd`,
  `TauCeti.TemperleyLieb.IsMarkovTrace.map_castAdd_succ_mul_natAdd_succ`,
  `TauCeti.TemperleyLieb.commute_castAdd_natAdd_succ`.
- Theorem:
  `TauCeti.MarkovBraid.componentCount_disjointUnion`,
  `TauCeti.MarkovBraid.componentCount_connectedSum_add_one`,
  `TauCeti.MarkovBraid.componentCount_connectedSum_eq_one_iff`,
  `TauCeti.MarkovBraid.isKnot_connectedSum_iff`,
  `TauCeti.MarkovBraid.not_isKnot_disjointUnion`,
  `TauCeti.MarkovBraid.jonesDelta_mul_jonesTrace_connectedSum`,
  `TauCeti.MarkovBraid.jonesTrace_disjointUnion`,
  `TauCeti.BraidWord.jonesPolynomial_closure_connectedSum`,
  `TauCeti.BraidWord.jonesPolynomial_closure_disjointUnion`,
  `TauCeti.MarkovBraid.jonesPolynomial_connectedSum`,
  `TauCeti.MarkovBraid.jonesPolynomial_disjointUnion`.
-/

public section

namespace TauCeti

namespace TemperleyLieb

section Embeddings

variable {R : Type*} [CommSemiring R] {δ : R}

/-- The bottom-strand $R$-algebra inclusion
$\iota_{n, m}^- : \mathrm{TL}_{n+1}(R, \delta) \to \mathrm{TL}_{n+m+1}(R, \delta)$ sending each
generator $e_i$ ($0 \le i < n$) to $e_i$ and leaving the top $m$ strands straight. -/
def castAdd {n : ℕ} (m : ℕ) :
    TemperleyLieb R δ (n + 1) →ₐ[R] TemperleyLieb R δ (n + m + 1) :=
  lift (fun i : Fin n ↦ e δ (Fin.castAdd m i)) (fun _ ↦ e_mul_self _)
    (fun h ↦ e_mul_e_mul_e (by simpa using h)) (fun h ↦ (commute_e (by simpa using h)).eq)

/-- Definitional unfolding of `TauCeti.TemperleyLieb.castAdd` via `TauCeti.TemperleyLieb.lift`. -/
theorem castAdd_def {n : ℕ} (m : ℕ) :
    castAdd (R := R) (δ := δ) (n := n) m =
      lift (n := n + 1) (fun i : Fin n ↦ e δ (Fin.castAdd m i)) (fun _ ↦ e_mul_self _)
        (fun h ↦ e_mul_e_mul_e (by simpa using h))
        (fun h ↦ (commute_e (by simpa using h)).eq) :=
  (rfl)

/-- The bottom-strand inclusion `castAdd m` sends generator `e δ i` to `e δ (Fin.castAdd m i)`. -/
@[simp, grind =]
theorem castAdd_e {n : ℕ} (m : ℕ) (i : Fin n) :
    castAdd m (e δ i : TemperleyLieb R δ (n + 1)) = e δ (Fin.castAdd m i) := by
  rw [castAdd_def, lift_e]

/-- Adding zero straight top strands via `castAdd 0` acts as the identity. -/
@[simp]
theorem castAdd_zero {n : ℕ} (x : TemperleyLieb R δ (n + 1)) :
    castAdd 0 x = x := by
  have h : (castAdd 0 : TemperleyLieb R δ (n + 1) →ₐ[R] TemperleyLieb R δ (n + 1)) =
      AlgHom.id R _ :=
    hom_ext fun i ↦ by rw [castAdd_e, AlgHom.id_apply]; rfl
  exact DFunLike.congr_fun h x

/-- Adding one straight top strand via `castAdd 1` agrees with `strandIncl`. -/
@[simp]
theorem castAdd_one {n : ℕ} :
    castAdd (R := R) (δ := δ) (n := n) 1 = strandIncl :=
  hom_ext fun i ↦ by rw [castAdd_e, strandIncl_e]; rfl

/-- Adding $m + 1$ straight top strands factors as adding $m$ strands followed by `strandIncl`. -/
theorem castAdd_succ {n : ℕ} (m : ℕ) (x : TemperleyLieb R δ (n + 1)) :
    castAdd (m + 1) x = strandIncl (castAdd m x) := by
  have h :
      (castAdd (m + 1) :
        TemperleyLieb R δ (n + 1) →ₐ[R] TemperleyLieb R δ (n + (m + 1) + 1)) =
        strandIncl.comp (castAdd m) :=
    hom_ext fun i ↦ by rw [castAdd_e, AlgHom.comp_apply, castAdd_e, strandIncl_e]; rfl
  exact DFunLike.congr_fun h x

/-- The top-strand $R$-algebra shift
$\iota_{n, m}^+ : \mathrm{TL}_{m+1}(R, \delta) \to \mathrm{TL}_{n+m+1}(R, \delta)$ sending each
generator $e_j$ ($0 \le j < m$) to $e_{n+j}$ and leaving the bottom $n$ strands straight. -/
def natAdd (n : ℕ) {m : ℕ} :
    TemperleyLieb R δ (m + 1) →ₐ[R] TemperleyLieb R δ (n + m + 1) :=
  lift (fun i : Fin m ↦ e δ (Fin.natAdd n i)) (fun _ ↦ e_mul_self _)
    (fun h ↦ e_mul_e_mul_e (by simp; omega)) (fun h ↦ (commute_e (by simp; omega)).eq)

/-- Definitional unfolding of `TauCeti.TemperleyLieb.natAdd` via `TauCeti.TemperleyLieb.lift`. -/
theorem natAdd_def (n : ℕ) {m : ℕ} :
    natAdd (R := R) (δ := δ) n (m := m) =
      lift (n := m + 1) (fun i : Fin m ↦ e δ (Fin.natAdd n i)) (fun _ ↦ e_mul_self _)
        (fun h ↦ e_mul_e_mul_e (by simp; omega))
        (fun h ↦ (commute_e (by simp; omega)).eq) :=
  (rfl)

/-- The top-strand shift `natAdd n` sends generator `e δ i` to `e δ (Fin.natAdd n i)`. -/
@[simp, grind =]
theorem natAdd_e (n : ℕ) {m : ℕ} (i : Fin m) :
    natAdd n (e δ i : TemperleyLieb R δ (m + 1)) = e δ (Fin.natAdd n i) := by
  rw [natAdd_def, lift_e]

/-- Shifting a one-strand Temperley–Lieb element onto strand `n` acts through `algebraMap`. -/
@[simp]
theorem natAdd_zero {n : ℕ} (y : TemperleyLieb R δ 1) :
    natAdd n y = algebraMap R (TemperleyLieb R δ (n + 0 + 1)) (algEquivOfLeOne δ le_rfl y) := by
  have hy := (algEquivOfLeOne δ le_rfl).symm_apply_apply y
  rw [algEquivOfLeOne_symm_apply] at hy
  conv_lhs => rw [← hy, AlgHom.commutes]

/-- Shifting onto the top strands commutes with adding a straight top strand via `strandIncl`. -/
theorem natAdd_strandIncl (n : ℕ) {m : ℕ} (y : TemperleyLieb R δ (m + 1)) :
    natAdd n (strandIncl y) = strandIncl (natAdd n y) := by
  have h :
      (natAdd n : TemperleyLieb R δ (m + 2) →ₐ[R] TemperleyLieb R δ (n + (m + 1) + 1)).comp
        strandIncl = strandIncl.comp (natAdd n) :=
    hom_ext fun i ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, strandIncl_e, natAdd_e, natAdd_e, strandIncl_e]
      congr 1
  exact DFunLike.congr_fun h y

/-- Elements placed on the bottom $n + 1$ strands and on the top $m + 1$ strands with no shared
strand commute in $\mathrm{TL}_{(n+1)+m+1}(R, \delta)$. -/
theorem commute_castAdd_natAdd_succ {n m : ℕ} (x : TemperleyLieb R δ (n + 1))
    (y : TemperleyLieb R δ (m + 1)) :
    Commute (castAdd m (strandIncl x)) (natAdd (n + 1) y) := by
  have hx : castAdd m (strandIncl x) ∈
      ((castAdd m).comp (strandIncl (R := R) (δ := δ) (n := n))).range := ⟨x, rfl⟩
  rw [← Algebra.map_top, ← adjoin_range_e, AlgHom.map_adjoin, ← Set.range_comp] at hx
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx ?_).symm
  rintro _ ⟨i, rfl⟩
  have hy : natAdd (n + 1) y ∈ (natAdd (R := R) (δ := δ) (n + 1) (m := m)).range := ⟨y, rfl⟩
  rw [← Algebra.map_top, ← adjoin_range_e, AlgHom.map_adjoin, ← Set.range_comp] at hy
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy ?_).symm
  rintro _ ⟨j, rfl⟩
  simp only [Function.comp_apply, AlgHom.comp_apply, strandIncl_e, castAdd_e, natAdd_e]
  exact commute_e (Or.inl (by simp; omega))

/-- **Shared-strand Markov trace factorization**: for any unnormalized Markov trace $\mathrm{tr}$
over a commutative semiring $R$, placing $x \in \mathrm{TL}_{n+1}(R, \delta)$ on strands
$0, \dots, n$ and $y \in \mathrm{TL}_{m+1}(R, \delta)$ on strands $n, \dots, n + m$ (sharing strand
$n$) satisfies
$\delta \cdot \mathrm{tr}_{n+m+1}(\iota_{n, m}^-(x) \cdot \iota_{n, m}^+(y)) =
\mathrm{tr}_{n+1}(x) \cdot \mathrm{tr}_{m+1}(y)$. -/
theorem IsMarkovTrace.mul_map_castAdd_mul_natAdd
    {tr : ∀ k : ℕ, TemperleyLieb R δ k →ₗ[R] R} (htr : IsMarkovTrace R δ tr) {n m : ℕ}
    (x : TemperleyLieb R δ (n + 1)) (y : TemperleyLieb R δ (m + 1)) :
    δ * tr (n + m + 1) (castAdd m x * natAdd n y) = tr (n + 1) x * tr (m + 1) y := by
  induction m with
  | zero =>
    have hy := (algEquivOfLeOne δ le_rfl).symm_apply_apply y
    rw [algEquivOfLeOne_symm_apply] at hy
    rw [natAdd_zero, castAdd_zero]
    conv_rhs => rw [← hy]
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
      map_smul, map_smul, htr.map_one, pow_one, smul_eq_mul, smul_eq_mul]
    ring
  | succ m ih =>
    let L : TemperleyLieb R δ (m + 2) →ₗ[R] R :=
      LinearMap.mulLeft R δ ∘ₗ tr (n + m + 2) ∘ₗ
        LinearMap.mulLeft R (castAdd (m + 1) x) ∘ₗ (natAdd n).toLinearMap
    let M : TemperleyLieb R δ (m + 2) →ₗ[R] R :=
      LinearMap.mulLeft R (tr (n + 1) x) ∘ₗ tr (m + 2)
    have hLM : L = M := by
      refine LinearMap.ext_on (span_strandIncl_union_strandIncl_mul_e_last_mul_eq_top m) ?_
      rintro _ (⟨a, rfl⟩ | ⟨⟨a, b⟩, rfl⟩)
      · simp only [L, M, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
        rw [castAdd_succ, natAdd_strandIncl, ← map_mul, htr.map_strandIncl, htr.map_strandIncl,
          ← mul_assoc, mul_comm δ δ, mul_assoc, ih a]
        ring
      · simp only [L, M, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
        rw [castAdd_succ, map_mul (natAdd n), map_mul (natAdd n), natAdd_strandIncl,
          natAdd_strandIncl, natAdd_e]
        have hlast : Fin.natAdd n (Fin.last m) = Fin.last (n + m) := Fin.ext (by simp)
        rw [hlast, ← mul_assoc (strandIncl (castAdd m x)),
          ← mul_assoc (strandIncl (castAdd m x)), ← map_mul strandIncl,
          htr.map_strandIncl_mul_e_last_mul, htr.map_strandIncl_mul_e_last_mul, mul_assoc,
          ← map_mul (natAdd n), ih (a * b)]
    exact DFunLike.congr_fun hLM y

/-- **Disjoint-strand Markov trace factorization**: for any unnormalized Markov trace $\mathrm{tr}$
over a commutative semiring $R$, placing $x \in \mathrm{TL}_{n+1}(R, \delta)$ on strands
$0, \dots, n$ and $y \in \mathrm{TL}_{m+1}(R, \delta)$ on strands $n + 1, \dots, n + m + 1$ with no
shared strand satisfies
$\mathrm{tr}_{(n+1)+m+1}(\iota_{n+1, m}^-(\iota(x)) \cdot \iota_{n+1, m}^+(y)) =
\mathrm{tr}_{n+1}(x) \cdot \mathrm{tr}_{m+1}(y)$ without cancelling $\delta$. -/
theorem IsMarkovTrace.map_castAdd_succ_mul_natAdd_succ
    {tr : ∀ k : ℕ, TemperleyLieb R δ k →ₗ[R] R} (htr : IsMarkovTrace R δ tr) {n m : ℕ}
    (x : TemperleyLieb R δ (n + 1)) (y : TemperleyLieb R δ (m + 1)) :
    tr ((n + 1) + m + 1) (castAdd m (strandIncl x) * natAdd (n + 1) y) =
      tr (n + 1) x * tr (m + 1) y := by
  induction m with
  | zero =>
    have hy := (algEquivOfLeOne δ le_rfl).symm_apply_apply y
    rw [algEquivOfLeOne_symm_apply] at hy
    rw [natAdd_zero, castAdd_zero]
    conv_rhs => rw [← hy]
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
      map_smul, map_smul, htr.map_strandIncl, htr.map_one, pow_one, smul_eq_mul, smul_eq_mul]
    ring
  | succ m ih =>
    let L : TemperleyLieb R δ (m + 2) →ₗ[R] R :=
      tr ((n + 1) + m + 2) ∘ₗ
        LinearMap.mulLeft R (castAdd (m + 1) (strandIncl x)) ∘ₗ (natAdd (n + 1)).toLinearMap
    let M : TemperleyLieb R δ (m + 2) →ₗ[R] R :=
      LinearMap.mulLeft R (tr (n + 1) x) ∘ₗ tr (m + 2)
    have hLM : L = M := by
      refine LinearMap.ext_on (span_strandIncl_union_strandIncl_mul_e_last_mul_eq_top m) ?_
      rintro _ (⟨a, rfl⟩ | ⟨⟨a, b⟩, rfl⟩)
      · simp only [L, M, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
        rw [castAdd_succ, natAdd_strandIncl, ← map_mul, htr.map_strandIncl, htr.map_strandIncl,
          ih a]
        ring
      · simp only [L, M, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
        rw [castAdd_succ, map_mul (natAdd (n + 1)), map_mul (natAdd (n + 1)), natAdd_strandIncl,
          natAdd_strandIncl, natAdd_e]
        have hlast : Fin.natAdd (n + 1) (Fin.last m) = Fin.last ((n + 1) + m) := Fin.ext (by simp)
        rw [hlast, ← mul_assoc (strandIncl (castAdd m (strandIncl x))),
          ← mul_assoc (strandIncl (castAdd m (strandIncl x))), ← map_mul strandIncl,
          htr.map_strandIncl_mul_e_last_mul, htr.map_strandIncl_mul_e_last_mul, mul_assoc,
          ← map_mul (natAdd (n + 1)), ih (a * b)]
    exact DFunLike.congr_fun hLM y

end Embeddings

end TemperleyLieb

namespace BraidGroup

open Equiv Equiv.Perm

/-- Placing a braid on the bottom $n + 1$ strands preserves its exponent sum. -/
theorem exponentSum_castAdd {n : ℕ} (m : ℕ) (b : BraidGroup (n + 1)) :
    ArtinGroup.exponentSum _ (castAdd m b) = ArtinGroup.exponentSum _ b := by
  have h : (ArtinGroup.exponentSum (CoxeterMatrix.A (n + m + 1 - 1))).comp (castAdd m) =
      ArtinGroup.exponentSum (CoxeterMatrix.A (n + 1 - 1)) :=
    hom_ext fun i ↦ by
      rw [MonoidHom.comp_apply, castAdd_sigma, exponentSum_sigma, exponentSum_sigma]
  exact DFunLike.congr_fun h b

/-- Shifting a braid onto the top $m + 1$ strands preserves its exponent sum. -/
theorem exponentSum_natAdd (n : ℕ) {m : ℕ} (b : BraidGroup (m + 1)) :
    ArtinGroup.exponentSum _ (natAdd n b) = ArtinGroup.exponentSum _ b := by
  have h : (ArtinGroup.exponentSum (CoxeterMatrix.A (n + m + 1 - 1))).comp (natAdd n) =
      ArtinGroup.exponentSum (CoxeterMatrix.A (m + 1 - 1)) :=
    hom_ext fun i ↦ by
      rw [MonoidHom.comp_apply, natAdd_sigma, exponentSum_sigma, exponentSum_sigma]
  exact DFunLike.congr_fun h b

/-- Braids placed on disjoint bottom and top blocks of strands commute. -/
theorem commute_castAdd_strandIncl_natAdd_succ {n m : ℕ} (b₁ : BraidGroup (n + 1))
    (b₂ : BraidGroup (m + 1)) :
    Commute (castAdd m (strandIncl b₁)) (natAdd (n + 1) b₂) := by
  induction b₁ using sigma_induction_on with
  | sigma i =>
    rw [strandIncl_sigma, castAdd_sigma]
    induction b₂ using sigma_induction_on with
    | sigma j =>
      rw [natAdd_sigma]
      exact sigma_mul_sigma_comm (Or.inl (by simp; omega))
    | one => simp
    | mul c d hc hd => rw [map_mul]; exact hc.mul_right hd
    | inv c hc => rw [map_inv]; exact hc.inv_right
  | one => simp
  | mul a b ha hb => rw [map_mul, map_mul]; exact ha.mul_left hb
  | inv a ha => rw [map_inv, map_inv]; exact ha.inv_left

/-- On the bottom `n + 1` strands, `castAdd m b` acts by the strand permutation of `b`. -/
@[simp]
theorem permHom_castAdd_castLE {n : ℕ} (m : ℕ) (b : BraidGroup (n + 1)) (i : Fin (n + 1)) :
    permHom (n + m + 1) (castAdd m b) (Fin.castLE (by omega) i) =
      Fin.castLE (by omega) (permHom (n + 1) b i) := by
  revert i
  induction b using sigma_induction_on with
  | sigma k =>
    intro i
    rw [castAdd_sigma, permHom_sigma, permHom_sigma, transposition_eq_swap_castSucc_succ,
      transposition_eq_swap_castSucc_succ]
    have h1 : (Fin.castAdd m k : Fin (n + m)).castSucc = Fin.castLE (by omega) k.castSucc :=
      Fin.ext (by simp)
    have h2 : (Fin.castAdd m k : Fin (n + m)).succ = Fin.castLE (by omega) k.succ :=
      Fin.ext (by simp)
    rw [h1, h2]
    exact ((Fin.castLE_injective (by omega)).map_swap _ _ _).symm
  | one => simp
  | mul b b' hb hb' =>
    intro i
    rw [map_mul, map_mul, map_mul, Perm.mul_apply, Perm.mul_apply, hb' i, hb]
  | inv b hb =>
    intro i
    rw [map_inv, map_inv, map_inv]
    refine (permHom (n + m + 1) (castAdd m b)).injective ?_
    rw [hb ((permHom (n + 1) b)⁻¹ i)]
    simp

/-- A braid placed on the bottom $n + 1$ strands fixes every strand strictly above strand $n$. -/
theorem permHom_castAdd_of_lt {n : ℕ} (m : ℕ) (b : BraidGroup (n + 1))
    {x : Fin (n + m + 1)} (hx : n < (x : ℕ)) :
    permHom (n + m + 1) (castAdd m b) x = x := by
  induction b using sigma_induction_on with
  | sigma k =>
    rw [castAdd_sigma, permHom_sigma, transposition_eq_swap]
    have h1 : x ≠ strand (Fin.castAdd m k) := by
      simp only [ne_eq, Fin.ext_iff, val_strand, Fin.val_castAdd]
      have := k.isLt; omega
    have h2 : x ≠ strandSucc (Fin.castAdd m k) := by
      simp only [ne_eq, Fin.ext_iff, val_strandSucc, Fin.val_castAdd]
      have := k.isLt; omega
    exact swap_apply_of_ne_of_ne h1 h2
  | one => simp
  | mul b b' hb hb' => rw [map_mul, map_mul, Perm.mul_apply, hb', hb]
  | inv b hb =>
    rw [map_inv, map_inv]
    refine (permHom (n + m + 1) (castAdd m b)).injective ?_
    rw [hb]
    simp

/-- On the top `m + 1` strands, `natAdd n b` acts by the shifted strand permutation of `b`. -/
@[simp]
theorem permHom_natAdd_natAdd (n : ℕ) {m : ℕ} (b : BraidGroup (m + 1)) (j : Fin (m + 1)) :
    permHom (n + m + 1) (natAdd n b) (Fin.natAdd n j) =
      Fin.natAdd n (permHom (m + 1) b j) := by
  revert j
  induction b using sigma_induction_on with
  | sigma k =>
    intro j
    rw [natAdd_sigma, permHom_sigma, permHom_sigma, transposition_eq_swap_castSucc_succ,
      transposition_eq_swap_castSucc_succ]
    have h1 : (Fin.natAdd n k : Fin (n + m)).castSucc = Fin.natAdd n k.castSucc :=
      Fin.ext (by simp)
    have h2 : (Fin.natAdd n k : Fin (n + m)).succ = Fin.natAdd n k.succ :=
      Fin.ext (by simp; omega)
    rw [h1, h2]
    exact ((Fin.natAdd_injective (m + 1) n).map_swap _ _ _).symm
  | one => simp
  | mul b b' hb hb' =>
    intro j
    rw [map_mul, map_mul, map_mul, Perm.mul_apply, Perm.mul_apply, hb' j, hb]
  | inv b hb =>
    intro j
    rw [map_inv, map_inv, map_inv]
    refine (permHom (n + m + 1) (natAdd n b)).injective ?_
    rw [hb ((permHom (m + 1) b)⁻¹ j)]
    simp

/-- A braid shifted onto the top $m + 1$ strands fixes every strand strictly below strand $n$. -/
theorem permHom_natAdd_of_lt (n : ℕ) {m : ℕ} (b : BraidGroup (m + 1))
    {x : Fin (n + m + 1)} (hx : (x : ℕ) < n) :
    permHom (n + m + 1) (natAdd n b) x = x := by
  induction b using sigma_induction_on with
  | sigma k =>
    rw [natAdd_sigma, permHom_sigma, transposition_eq_swap]
    have h1 : x ≠ strand (Fin.natAdd n k) := by
      simp only [ne_eq, Fin.ext_iff, val_strand, Fin.val_natAdd]
      omega
    have h2 : x ≠ strandSucc (Fin.natAdd n k) := by
      simp only [ne_eq, Fin.ext_iff, val_strandSucc, Fin.val_natAdd]
      omega
    exact swap_apply_of_ne_of_ne h1 h2
  | one => simp
  | mul b b' hb hb' => rw [map_mul, map_mul, Perm.mul_apply, hb', hb]
  | inv b hb =>
    rw [map_inv, map_inv]
    refine (permHom (n + m + 1) (natAdd n b)).injective ?_
    rw [hb]
    simp

end BraidGroup

namespace TemperleyLieb

section JonesIntertwining

variable {R : Type*} [CommRing R]

/-- The Jones representation intertwines `BraidGroup.castAdd` with `TemperleyLieb.castAdd`. -/
@[simp]
theorem jones_castAdd {n : ℕ} (m : ℕ) (a : Rˣ) (b : BraidGroup (n + 1)) :
    (jones (n + m + 1) a (BraidGroup.castAdd m b) :
        TemperleyLieb R (jonesDelta a) (n + m + 1)) =
      castAdd m (jones (n + 1) a b : TemperleyLieb R (jonesDelta a) (n + 1)) := by
  have h : (jones (n + m + 1) a).comp (BraidGroup.castAdd m) =
      (Units.map (castAdd m : TemperleyLieb R (jonesDelta a) (n + 1) →ₐ[R] _).toMonoidHom).comp
        (jones (n + 1) a) :=
    BraidGroup.hom_ext fun i ↦ Units.ext <| by simp
  exact congrArg Units.val (DFunLike.congr_fun h b)

/-- The Jones representation intertwines `BraidGroup.natAdd` with `TemperleyLieb.natAdd`. -/
@[simp]
theorem jones_natAdd (n : ℕ) {m : ℕ} (a : Rˣ) (b : BraidGroup (m + 1)) :
    (jones (n + m + 1) a (BraidGroup.natAdd n b) :
        TemperleyLieb R (jonesDelta a) (n + m + 1)) =
      natAdd n (jones (m + 1) a b : TemperleyLieb R (jonesDelta a) (m + 1)) := by
  have h : (jones (n + m + 1) a).comp (BraidGroup.natAdd n) =
      (Units.map (natAdd n : TemperleyLieb R (jonesDelta a) (m + 1) →ₐ[R] _).toMonoidHom).comp
        (jones (m + 1) a) :=
    BraidGroup.hom_ext fun i ↦ Units.ext <| by simp
  exact congrArg Units.val (DFunLike.congr_fun h b)

end JonesIntertwining

end TemperleyLieb

namespace MarkovBraid

open BraidGroup TemperleyLieb Equiv Equiv.Perm

/-- The **connected sum** $\beta_1 \# \beta_2$ of two Markov braids $\beta_1 = (n, b_1)$ and
$\beta_2 = (m, b_2)$: the braid on $n + m + 1$ strands placing $b_1$ on strands $0, \dots, n$ and
$b_2$ on strands $n, \dots, n + m$, sharing the middle strand $n$. -/
@[expose] def connectedSum (β₁ β₂ : MarkovBraid) : MarkovBraid :=
  ⟨β₁.predStrands + β₂.predStrands,
    BraidGroup.castAdd β₂.predStrands β₁.braid *
      BraidGroup.natAdd β₁.predStrands β₂.braid⟩

/-- Definitional equation of `TauCeti.MarkovBraid.connectedSum`. -/
theorem connectedSum_def (β₁ β₂ : MarkovBraid) :
    β₁.connectedSum β₂ =
      ⟨β₁.predStrands + β₂.predStrands,
        BraidGroup.castAdd β₂.predStrands β₁.braid *
          BraidGroup.natAdd β₁.predStrands β₂.braid⟩ :=
  (rfl)

/-- The connected sum `β₁.connectedSum β₂` has `β₁.predStrands + β₂.predStrands + 1` strands. -/
@[simp, grind =]
theorem predStrands_connectedSum (β₁ β₂ : MarkovBraid) :
    (β₁.connectedSum β₂).predStrands = β₁.predStrands + β₂.predStrands :=
  (rfl)

/-- The underlying braid of `β₁.connectedSum β₂` is the shared-strand product of `β₁` and `β₂`. -/
@[simp, grind =]
theorem braid_connectedSum (β₁ β₂ : MarkovBraid) :
    (β₁.connectedSum β₂).braid =
      BraidGroup.castAdd β₂.predStrands β₁.braid *
        BraidGroup.natAdd β₁.predStrands β₂.braid :=
  (rfl)

/-- Explicit formula for `connectedSum` on `MarkovBraid` pairs `⟨n, b₁⟩` and `⟨m, b₂⟩`. -/
@[simp, grind =]
theorem connectedSum_mk {n m : ℕ} (b₁ : BraidGroup (n + 1)) (b₂ : BraidGroup (m + 1)) :
    connectedSum ⟨n, b₁⟩ ⟨m, b₂⟩ =
      ⟨n + m, BraidGroup.castAdd m b₁ * BraidGroup.natAdd n b₂⟩ :=
  (rfl)

/-- The **disjoint union** $\beta_1 \sqcup \beta_2$ of two Markov braids $\beta_1 = (n, b_1)$ and
$\beta_2 = (m, b_2)$: the braid on $(n + 1) + m + 1$ strands placing $b_1$ on strands $0, \dots, n$
and $b_2$ on strands $n + 1, \dots, n + 1 + m$ with no shared strands. -/
@[expose] def disjointUnion (β₁ β₂ : MarkovBraid) : MarkovBraid :=
  ⟨(β₁.predStrands + 1) + β₂.predStrands,
    BraidGroup.castAdd β₂.predStrands (BraidGroup.strandIncl β₁.braid) *
      BraidGroup.natAdd (β₁.predStrands + 1) β₂.braid⟩

/-- Definitional equation of `TauCeti.MarkovBraid.disjointUnion`. -/
theorem disjointUnion_def (β₁ β₂ : MarkovBraid) :
    β₁.disjointUnion β₂ =
      ⟨(β₁.predStrands + 1) + β₂.predStrands,
        BraidGroup.castAdd β₂.predStrands (BraidGroup.strandIncl β₁.braid) *
          BraidGroup.natAdd (β₁.predStrands + 1) β₂.braid⟩ :=
  (rfl)

/-- The disjoint union `β₁.disjointUnion β₂` has `(β₁.predStrands + 1) + β₂.predStrands`
predecessor strands. -/
@[simp, grind =]
theorem predStrands_disjointUnion (β₁ β₂ : MarkovBraid) :
    (β₁.disjointUnion β₂).predStrands = (β₁.predStrands + 1) + β₂.predStrands :=
  (rfl)

/-- The underlying braid of `β₁.disjointUnion β₂` places `β₁` and `β₂` on disjoint blocks. -/
@[simp, grind =]
theorem braid_disjointUnion (β₁ β₂ : MarkovBraid) :
    (β₁.disjointUnion β₂).braid =
      BraidGroup.castAdd β₂.predStrands (BraidGroup.strandIncl β₁.braid) *
        BraidGroup.natAdd (β₁.predStrands + 1) β₂.braid :=
  (rfl)

/-- Explicit formula for `disjointUnion` on `MarkovBraid` pairs `⟨n, b₁⟩` and `⟨m, b₂⟩`. -/
@[simp, grind =]
theorem disjointUnion_mk {n m : ℕ} (b₁ : BraidGroup (n + 1)) (b₂ : BraidGroup (m + 1)) :
    disjointUnion ⟨n, b₁⟩ ⟨m, b₂⟩ =
      ⟨(n + 1) + m,
        BraidGroup.castAdd m (BraidGroup.strandIncl b₁) * BraidGroup.natAdd (n + 1) b₂⟩ :=
  (rfl)

/-- Mirror reflection distributes over connected sums of Markov braids:
$\overline{\beta_1 \# \beta_2} = \overline{\beta_1} \# \overline{\beta_2}$. -/
@[simp, grind =]
theorem mirror_connectedSum (β₁ β₂ : MarkovBraid) :
    (β₁.connectedSum β₂).mirror = β₁.mirror.connectedSum β₂.mirror := by
  rcases β₁ with ⟨n, b₁⟩
  rcases β₂ with ⟨m, b₂⟩
  rw [connectedSum_mk, mirror_mk, mirror_mk, mirror_mk, connectedSum_mk, map_mul,
    mirror_castAdd, mirror_natAdd]

/-- Mirror reflection distributes over disjoint unions of Markov braids:
$\overline{\beta_1 \sqcup \beta_2} = \overline{\beta_1} \sqcup \overline{\beta_2}$. -/
@[simp, grind =]
theorem mirror_disjointUnion (β₁ β₂ : MarkovBraid) :
    (β₁.disjointUnion β₂).mirror = β₁.mirror.disjointUnion β₂.mirror := by
  rcases β₁ with ⟨n, b₁⟩
  rcases β₂ with ⟨m, b₂⟩
  rw [disjointUnion_mk, mirror_mk, mirror_mk, mirror_mk, disjointUnion_mk, map_mul,
    mirror_castAdd, mirror_strandIncl, mirror_natAdd]

/-- **Closure component count of a disjoint union**:
$c(\beta_1 \sqcup \beta_2) = c(\beta_1) + c(\beta_2)$. -/
@[simp]
theorem componentCount_disjointUnion (β₁ β₂ : MarkovBraid) :
    (β₁.disjointUnion β₂).componentCount = β₁.componentCount + β₂.componentCount := by
  rcases β₁ with ⟨n, b₁⟩
  rcases β₂ with ⟨m, b₂⟩
  rw [disjointUnion_mk, componentCount_eq_orbitCount, componentCount_eq_orbitCount,
    componentCount_eq_orbitCount]
  let e : Fin (n + 1) ⊕ Fin (m + 1) ≃ Fin ((n + 1) + (m + 1)) := finSumFinEquiv
  have hperm : permHom ((n + 1) + m + 1)
      (BraidGroup.castAdd m (BraidGroup.strandIncl b₁) * BraidGroup.natAdd (n + 1) b₂) =
      e.permCongr (Perm.sumCongr (permHom (n + 1) b₁) (permHom (m + 1) b₂)) := by
    refine Equiv.ext fun x ↦ ?_
    obtain ⟨s, rfl⟩ := e.surjective x
    rw [map_mul, Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rcases s with i | j
    · have hi : e (.inl i) = Fin.castLE (by omega) i.castSucc := Fin.ext (by simp [e])
      have hi_lt : (e (.inl i) : ℕ) < n + 1 := by simp [e, i.isLt]
      rw [Perm.sumCongr_apply, Sum.map_inl, permHom_natAdd_of_lt (n + 1) b₂ hi_lt, hi,
        permHom_castAdd_castLE, permHom_strandIncl_castSucc]
      exact Fin.ext (by simp [e])
    · have hj : e (.inr j) = Fin.natAdd (n + 1) j := Fin.ext (by simp [e])
      rw [Perm.sumCongr_apply, Sum.map_inr, hj, permHom_natAdd_natAdd]
      by_cases h0 : (permHom (m + 1) b₂ j : ℕ) = 0
      · have hlast : Fin.natAdd (n + 1) (permHom (m + 1) b₂ j) =
            Fin.castLE (by omega) (Fin.last (n + 1)) := Fin.ext (by simp [h0])
        rw [hlast, permHom_castAdd_castLE, permHom_strandIncl_last, ← hlast]
        exact Fin.ext (by simp [e])
      · have hgt : n + 1 <
            ((Fin.natAdd (n + 1) (permHom (m + 1) b₂ j) : Fin ((n + 1) + m + 1)) : ℕ) := by
          rw [Fin.val_natAdd]; omega
        rw [permHom_castAdd_of_lt m (BraidGroup.strandIncl b₁) hgt]
        exact Fin.ext (by simp [e])
  change orbitCount (permHom ((n + 1) + m + 1)
    (BraidGroup.castAdd m (BraidGroup.strandIncl b₁) * BraidGroup.natAdd (n + 1) b₂)) =
    orbitCount (permHom (n + 1) b₁) + orbitCount (permHom (m + 1) b₂)
  rw [hperm, Equiv.orbitCount_permCongr, Perm.orbitCount_sumCongr]

private def sharedStrandIncl (n m : ℕ) (x : Fin (n + m + 1)) : Fin (n + 1) ⊕ Fin (m + 1) :=
  if h : (x : ℕ) ≤ n then .inl ⟨x, by omega⟩ else .inr ⟨(x : ℕ) - n, by omega⟩

private theorem sharedStrandIncl_castLE {n m : ℕ} (i : Fin (n + 1)) :
    sharedStrandIncl n m (Fin.castLE (by omega) i) = .inl i := by
  have hi : (i : ℕ) ≤ n := by have := i.isLt; omega
  simp [sharedStrandIncl, hi]

private theorem sharedStrandIncl_natAdd_of_ne_zero {n m : ℕ} {j : Fin (m + 1)} (hj : j ≠ 0) :
    sharedStrandIncl n m (Fin.natAdd n j) = .inr j := by
  have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
  have hgt : ¬ (n + (j : ℕ) ≤ n) := by omega
  simp only [sharedStrandIncl, Fin.val_natAdd, hgt, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]
  omega

private theorem apply_permHom_natAdd_entry {n m : ℕ} (b₁ : BraidGroup (n + 1))
    (b₂ : BraidGroup (m + 1)) (j : Fin (m + 1)) :
    sharedStrandIncl n m (permHom (n + m + 1) (BraidGroup.castAdd m b₁)
      (Fin.natAdd n (permHom (m + 1) b₂ j))) =
      swap (.inl (permHom (n + 1) b₁ (Fin.last n))) (.inr 0) (.inr (permHom (m + 1) b₂ j)) := by
  set k := permHom (m + 1) b₂ j
  by_cases h0 : k = 0
  · have hnat0 : Fin.natAdd n k = Fin.castLE (by omega) (Fin.last n) := Fin.ext (by simp [h0])
    rw [hnat0, permHom_castAdd_castLE, sharedStrandIncl_castLE, h0, swap_apply_right]
  · have hpos : 0 < (k : ℕ) := Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h)
    have hgt : n < ((Fin.natAdd n k : Fin (n + m + 1)) : ℕ) := by
      rw [Fin.val_natAdd]; omega
    have hne : (Sum.inr k : Fin (n + 1) ⊕ Fin (m + 1)) ≠ .inr 0 := fun h ↦ h0 (Sum.inr.inj h)
    rw [permHom_castAdd_of_lt m b₁ hgt, sharedStrandIncl_natAdd_of_ne_zero h0,
      swap_apply_of_ne_of_ne (by simp) hne]

/-- **Closure component count of a connected sum**:
$c(\beta_1 \# \beta_2) + 1 = c(\beta_1) + c(\beta_2)$. -/
theorem componentCount_connectedSum_add_one (β₁ β₂ : MarkovBraid) :
    (β₁.connectedSum β₂).componentCount + 1 =
      β₁.componentCount + β₂.componentCount := by
  rcases β₁ with ⟨n, b₁⟩
  rcases β₂ with ⟨m, b₂⟩
  rw [connectedSum_mk, componentCount_eq_orbitCount, componentCount_eq_orbitCount,
    componentCount_eq_orbitCount]
  change orbitCount
      (permHom (n + m + 1) (BraidGroup.castAdd m b₁ * BraidGroup.natAdd n b₂)) + 1 =
    orbitCount (permHom (n + 1) b₁) + orbitCount (permHom (m + 1) b₂)
  let π₁ := permHom (n + 1) b₁
  let π₂ := permHom (m + 1) b₂
  let π := permHom (n + m + 1) (BraidGroup.castAdd m b₁ * BraidGroup.natAdd n b₂)
  let f := sharedStrandIncl n m
  have hf_inj : Function.Injective f := by
    intro x y hxy
    dsimp only [f, sharedStrandIncl] at hxy
    split_ifs at hxy with hx hy hy <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] at hxy
    · exact Fin.ext hxy
    · exact Fin.ext (by omega)
  have hf_ne : ∀ x, f x ≠ .inr 0 := by
    intro x
    dsimp only [f, sharedStrandIncl]
    split_ifs with hx
    · simp
    · simp [Fin.ext_iff]; omega
  have hf_surj : ∀ y : Fin (n + 1) ⊕ Fin (m + 1), y ≠ .inr 0 → ∃ x, f x = y := by
    rintro (i | j) hy
    · exact ⟨Fin.castLE (by omega) i, sharedStrandIncl_castLE i⟩
    · exact ⟨Fin.natAdd n j,
        sharedStrandIncl_natAdd_of_ne_zero (fun h ↦ hy (congrArg Sum.inr h))⟩
  let sL : Perm (Fin (n + 1) ⊕ Fin (m + 1)) := swap (.inl (π₁ (Fin.last n))) (.inr 0)
  let sR : Perm (Fin (n + 1) ⊕ Fin (m + 1)) := swap (.inl (Fin.last n)) (.inr 0)
  let τ : Perm (Fin (n + 1) ⊕ Fin (m + 1)) := sL * Perm.sumCongr π₁ π₂ * sR
  have hτ_fix : τ (.inr 0) = .inr 0 := by
    simp only [τ, sL, sR, Perm.mul_apply, swap_apply_right, Perm.sumCongr_apply, Sum.map_inl,
      swap_apply_left]
  have hsemiconj : Function.Semiconj f π τ := by
    intro x
    change f (permHom (n + m + 1)
      (BraidGroup.castAdd m b₁ * BraidGroup.natAdd n b₂) x) = τ (f x)
    rw [map_mul, Perm.mul_apply]
    by_cases hlt : (x : ℕ) < n
    · let i : Fin (n + 1) := ⟨x, by omega⟩
      have hx_eq : x = Fin.castLE (by omega) i := Fin.ext rfl
      have hi_ne : (Sum.inl i : Fin (n + 1) ⊕ Fin (m + 1)) ≠ .inl (Fin.last n) := by
        simp [i, Fin.ext_iff]; omega
      have hπ₁_ne :
          (Sum.inl (π₁ i) : Fin (n + 1) ⊕ Fin (m + 1)) ≠ .inl (π₁ (Fin.last n)) :=
        fun h ↦ hi_ne (congrArg Sum.inl (π₁.injective (Sum.inl.inj h)))
      rw [permHom_natAdd_of_lt n b₂ hlt, hx_eq]
      dsimp only [f]
      rw [permHom_castAdd_castLE, sharedStrandIncl_castLE, sharedStrandIncl_castLE]
      simp only [τ, sL, sR, Perm.mul_apply]
      rw [swap_apply_of_ne_of_ne hi_ne (by simp), Perm.sumCongr_apply, Sum.map_inl,
        swap_apply_of_ne_of_ne hπ₁_ne (by simp)]
    · by_cases heq : (x : ℕ) = n
      · have hx_cast : x = Fin.castLE (by omega) (Fin.last n) := Fin.ext heq
        have hx_nat : x = Fin.natAdd n (0 : Fin (m + 1)) := Fin.ext (by simp [heq])
        have hfx : f x = .inl (Fin.last n) := by rw [hx_cast]; exact sharedStrandIncl_castLE _
        rw [hfx, hx_nat, permHom_natAdd_natAdd]
        simp only [τ, sL, sR, Perm.mul_apply, swap_apply_left, Perm.sumCongr_apply, Sum.map_inr]
        exact apply_permHom_natAdd_entry b₁ b₂ 0
      · let j : Fin (m + 1) := ⟨(x : ℕ) - n, by omega⟩
        have hj0 : j ≠ 0 := by simp [j, Fin.ext_iff]; omega
        have hj_inr : (Sum.inr j : Fin (n + 1) ⊕ Fin (m + 1)) ≠ .inr 0 :=
          fun h ↦ hj0 (Sum.inr.inj h)
        have hx_nat : x = Fin.natAdd n j := Fin.ext (by simp [j]; omega)
        rw [hx_nat, permHom_natAdd_natAdd]
        dsimp only [f]
        rw [sharedStrandIncl_natAdd_of_ne_zero hj0]
        simp only [τ, sL, sR, Perm.mul_apply]
        rw [swap_apply_of_ne_of_ne (by simp) hj_inr, Perm.sumCongr_apply, Sum.map_inr]
        exact apply_permHom_natAdd_entry b₁ b₂ j
  have hextend := orbitCount_add_one_eq_of_semiconj hf_inj hf_ne hf_surj hsemiconj
  have hsplice : orbitCount (τ * sL) + 1 = orbitCount τ :=
    orbitCount_mul_swap_add_one hτ_fix (by simp)
  have hconj : orbitCount (τ * sL) = orbitCount (Perm.sumCongr π₁ π₂ * sR) := by
    rw [show τ * sL = sL * (Perm.sumCongr π₁ π₂ * sR) * sL⁻¹ by
      simp only [τ, sL, swap_inv, mul_assoc], orbitCount_conj]
  have hmerge :
      orbitCount (Perm.sumCongr π₁ π₂ * sR) + 1 = orbitCount (Perm.sumCongr π₁ π₂) :=
    orbitCount_mul_swap_add_one_of_not_sameCycle
      (Perm.not_sameCycle_sumCongr_inl_inr π₁ π₂ (Fin.last n) 0)
  rw [Perm.orbitCount_sumCongr] at hmerge
  dsimp only [π, π₁, π₂] at hextend hmerge hconj
  omega

/-- A connected sum $\beta_1 \# \beta_2$ presents a knot ($c(\beta_1 \# \beta_2) = 1$) if and only
if both $\beta_1$ and $\beta_2$ present knots ($c(\beta_1) = 1$ and $c(\beta_2) = 1$). -/
@[simp]
theorem componentCount_connectedSum_eq_one_iff (β₁ β₂ : MarkovBraid) :
    (β₁.connectedSum β₂).componentCount = 1 ↔
      β₁.componentCount = 1 ∧ β₂.componentCount = 1 := by
  have hsum := componentCount_connectedSum_add_one β₁ β₂
  have h₁ := componentCount_pos β₁
  have h₂ := componentCount_pos β₂
  omega

/-- A connected sum $\beta_1 \# \beta_2$ presents a knot if and only if both $\beta_1$ and $\beta_2$
present knots. -/
@[simp high, grind =]
theorem isKnot_connectedSum_iff (β₁ β₂ : MarkovBraid) :
    (β₁.connectedSum β₂).IsKnot ↔ β₁.IsKnot ∧ β₂.IsKnot := by
  rw [isKnot_iff, isKnot_iff, isKnot_iff, componentCount_connectedSum_eq_one_iff]

/-- No disjoint union $\beta_1 \sqcup \beta_2$ of Markov braids presents a knot, since its closure
has $c(\beta_1) + c(\beta_2) \ge 2$ components. -/
theorem not_isKnot_disjointUnion (β₁ β₂ : MarkovBraid) :
    ¬ (β₁.disjointUnion β₂).IsKnot := by
  rw [isKnot_iff, componentCount_disjointUnion]
  have h₁ := componentCount_pos β₁
  have h₂ := componentCount_pos β₂
  omega

section JonesTrace

variable {R : Type*} [CommRing R]

/-- **Jones trace factorization for connected sums**: over every commutative ring $R$ and for every
unit $a \in R^\times$,
$\delta(a) \cdot \mathrm{tr}_{\mathrm{Jones}}(\beta_1 \# \beta_2, a) =
\mathrm{tr}_{\mathrm{Jones}}(\beta_1, a) \cdot \mathrm{tr}_{\mathrm{Jones}}(\beta_2, a)$. -/
theorem jonesDelta_mul_jonesTrace_connectedSum (β₁ β₂ : MarkovBraid) (a : Rˣ) :
    jonesDelta a * (β₁.connectedSum β₂).jonesTrace a =
      β₁.jonesTrace a * β₂.jonesTrace a := by
  rcases β₁ with ⟨n, b₁⟩
  rcases β₂ with ⟨m, b₂⟩
  simp only [jonesTrace_def, connectedSum_mk, map_mul, BraidGroup.exponentSum_castAdd,
    BraidGroup.exponentSum_natAdd, toAdd_mul, neg_add, zpow_add, Units.val_mul,
    jones_castAdd, jones_natAdd]
  have htr := (isMarkovTrace_markovTrace (a ^ 2)
    (jonesDelta_eq_neg_sq_add_inv_sq a)).mul_map_castAdd_mul_natAdd
      (jones (n + 1) a b₁ : TemperleyLieb R (jonesDelta a) (n + 1))
      (jones (m + 1) a b₂ : TemperleyLieb R (jonesDelta a) (m + 1))
  linear_combination
    (((-a ^ 3) ^ (-Multiplicative.toAdd (ArtinGroup.exponentSum _ b₁)) : Rˣ) : R) *
      (((-a ^ 3) ^ (-Multiplicative.toAdd (ArtinGroup.exponentSum _ b₂)) : Rˣ) : R) * htr

/-- **Jones trace factorization for disjoint unions**: over every commutative ring $R$ and for
every unit $a \in R^\times$,
$\mathrm{tr}_{\mathrm{Jones}}(\beta_1 \sqcup \beta_2, a) =
\mathrm{tr}_{\mathrm{Jones}}(\beta_1, a) \cdot \mathrm{tr}_{\mathrm{Jones}}(\beta_2, a)$. -/
@[simp]
theorem jonesTrace_disjointUnion (β₁ β₂ : MarkovBraid) (a : Rˣ) :
    (β₁.disjointUnion β₂).jonesTrace a = β₁.jonesTrace a * β₂.jonesTrace a := by
  rcases β₁ with ⟨n, b₁⟩
  rcases β₂ with ⟨m, b₂⟩
  simp only [jonesTrace_def, disjointUnion_mk, map_mul, BraidGroup.exponentSum_castAdd,
    BraidGroup.exponentSum_strandIncl, BraidGroup.exponentSum_natAdd, toAdd_mul, neg_add,
    zpow_add, Units.val_mul, jones_castAdd, jones_strandIncl, jones_natAdd]
  have htr := (isMarkovTrace_markovTrace (a ^ 2)
    (jonesDelta_eq_neg_sq_add_inv_sq a)).map_castAdd_succ_mul_natAdd_succ
      (jones (n + 1) a b₁ : TemperleyLieb R (jonesDelta a) (n + 1))
      (jones (m + 1) a b₂ : TemperleyLieb R (jonesDelta a) (m + 1))
  linear_combination
    (((-a ^ 3) ^ (-Multiplicative.toAdd (ArtinGroup.exponentSum _ b₁)) : Rˣ) : R) *
      (((-a ^ 3) ^ (-Multiplicative.toAdd (ArtinGroup.exponentSum _ b₂)) : Rˣ) : R) * htr

end JonesTrace

end MarkovBraid

namespace BraidWord

open BraidGroup TemperleyLieb LaurentPolynomial

/-- The **disjoint union** of two braid words $w_1$ on $n + 1$ strands and $w_2$ on $m + 1$ strands:
$w_1$ placed on strands $0, \dots, n$ (via `strandIncl` then `castAdd`) followed by $w_2$ placed on
strands $n + 1, \dots, n + 1 + m$ with no shared strands. -/
def disjointUnion {n m : ℕ} (w₁ : BraidWord (n + 1)) (w₂ : BraidWord (m + 1)) :
    BraidWord ((n + 1) + m + 1) :=
  w₁.strandIncl.connectedSum w₂

/-- Definitional equation of `TauCeti.BraidWord.disjointUnion`. -/
theorem disjointUnion_def {n m : ℕ} (w₁ : BraidWord (n + 1)) (w₂ : BraidWord (m + 1)) :
    w₁.disjointUnion w₂ = w₁.strandIncl.connectedSum w₂ :=
  (rfl)

/-- The length of a disjoint union of braid words equals the sum of their lengths. -/
@[simp]
theorem length_disjointUnion {n m : ℕ} (w₁ : BraidWord (n + 1)) (w₂ : BraidWord (m + 1)) :
    List.length (α := Fin ((n + 1) + m) × ℤˣ) (w₁.disjointUnion w₂) =
      w₁.length + w₂.length := by
  rw [disjointUnion_def, length_connectedSum, length_strandIncl]

/-- The braid represented by `w₁.disjointUnion w₂` is the disjoint-strand product of `w₁` and
`w₂`. -/
@[simp, grind =]
theorem toBraid_disjointUnion {n m : ℕ} (w₁ : BraidWord (n + 1)) (w₂ : BraidWord (m + 1)) :
    (w₁.disjointUnion w₂).toBraid =
      BraidGroup.castAdd m (BraidGroup.strandIncl w₁.toBraid) *
        BraidGroup.natAdd (n + 1) w₂.toBraid := by
  rw [disjointUnion_def, toBraid_connectedSum, toBraid_strandIncl]

private theorem jonesDelta_unit_T_ne_zero :
    jonesDelta ((isUnit_T (R := ℤ) 1).unit) ≠ (0 : ℤ[T;T⁻¹]) := by
  intro h
  have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 2) h
  have h1 : (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹])) = T 1 := IsUnit.unit_spec _
  have h2 : ((((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) = T (-1) := by
    simpa using val_isUnit_T_unit_inv_pow (R := ℤ) 1 1
  rw [jonesDelta_def, h1, h2, T_pow, T_pow] at hc
  simp at hc

/-- **Multiplicativity of the closed-braid Jones polynomial under connected sum**: for arbitrary
braid words $w_1$ on $n + 1$ strands and $w_2$ on $m + 1$ strands,
$V_{\widehat{w_1 \# w_2}}(T) = V_{\widehat{w_1}}(T) \cdot V_{\widehat{w_2}}(T)$ in
$\mathbb{Z}[T, T^{-1}]$. -/
@[simp]
theorem jonesPolynomial_closure_connectedSum {n m : ℕ} (w₁ : BraidWord (n + 1))
    (w₂ : BraidWord (m + 1)) :
    (w₁.connectedSum w₂).closure.jonesPolynomial =
      w₁.closure.jonesPolynomial * w₂.closure.jonesPolynomial := by
  let A : ℤ[T;T⁻¹]ˣ := (isUnit_T (R := ℤ) 1).unit
  refine eval₂_C_inv_pow_injective two_ne_zero ?_
  rw [← Subsingleton.elim (Int.castRingHom ℤ[T;T⁻¹]) C, map_mul,
    OrientedPDCode.eval₂_jonesPolynomial, OrientedPDCode.eval₂_jonesPolynomial,
    OrientedPDCode.eval₂_jonesPolynomial]
  apply mul_left_cancel₀ jonesDelta_unit_T_ne_zero
  apply mul_left_cancel₀ jonesDelta_unit_T_ne_zero
  have hconn : (⟨n + m, (w₁.connectedSum w₂).toBraid⟩ : MarkovBraid) =
      MarkovBraid.connectedSum ⟨n, w₁.toBraid⟩ ⟨m, w₂.toBraid⟩ := by
    simp
  have htr := MarkovBraid.jonesDelta_mul_jonesTrace_connectedSum
    ⟨n, w₁.toBraid⟩ ⟨m, w₂.toBraid⟩ A
  rw [← hconn, jonesTrace_toBraid, jonesTrace_toBraid, jonesTrace_toBraid] at htr
  linear_combination htr

/-- **Disjoint-union formula for the closed-braid Jones polynomial**: for arbitrary braid words
$w_1$ on $n + 1$ strands and $w_2$ on $m + 1$ strands,
$V_{\widehat{w_1 \sqcup w_2}}(T) = -(T + T^{-1}) \cdot V_{\widehat{w_1}}(T) \cdot
V_{\widehat{w_2}}(T)$ in $\mathbb{Z}[T, T^{-1}]$. -/
@[simp]
theorem jonesPolynomial_closure_disjointUnion {n m : ℕ} (w₁ : BraidWord (n + 1))
    (w₂ : BraidWord (m + 1)) :
    (w₁.disjointUnion w₂).closure.jonesPolynomial =
      -(T 1 + T (-1)) * w₁.closure.jonesPolynomial * w₂.closure.jonesPolynomial := by
  let A : ℤ[T;T⁻¹]ˣ := (isUnit_T (R := ℤ) 1).unit
  refine eval₂_C_inv_pow_injective two_ne_zero ?_
  rw [← Subsingleton.elim (Int.castRingHom ℤ[T;T⁻¹]) C, map_mul, map_mul,
    OrientedPDCode.eval₂_jonesPolynomial, OrientedPDCode.eval₂_jonesPolynomial,
    OrientedPDCode.eval₂_jonesPolynomial]
  have hloop :
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (A⁻¹ ^ 2) (-(T 1 + T (-1)) : ℤ[T;T⁻¹]) =
        jonesDelta A := by
    simp [jonesDelta_def, add_comm]
  rw [hloop]
  apply mul_left_cancel₀ jonesDelta_unit_T_ne_zero
  have hdisj : (⟨(n + 1) + m, (w₁.disjointUnion w₂).toBraid⟩ : MarkovBraid) =
      MarkovBraid.disjointUnion ⟨n, w₁.toBraid⟩ ⟨m, w₂.toBraid⟩ := by
    simp
  have htr := MarkovBraid.jonesTrace_disjointUnion ⟨n, w₁.toBraid⟩ ⟨m, w₂.toBraid⟩ A
  rw [← hdisj, jonesTrace_toBraid, jonesTrace_toBraid, jonesTrace_toBraid] at htr
  linear_combination htr

end BraidWord

namespace MarkovBraid

open LaurentPolynomial

/-- **Multiplicativity of the closed-braid Jones polynomial under connected sum**: for arbitrary
Markov braids $\beta_1$ and $\beta_2$,
$V(\beta_1 \# \beta_2) = V(\beta_1) \cdot V(\beta_2)$ in $\mathbb{Z}[T, T^{-1}]$. -/
@[simp, grind =]
theorem jonesPolynomial_connectedSum (β₁ β₂ : MarkovBraid) :
    (β₁.connectedSum β₂).jonesPolynomial = β₁.jonesPolynomial * β₂.jonesPolynomial := by
  rcases β₁ with ⟨n, b₁⟩
  rcases β₂ with ⟨m, b₂⟩
  obtain ⟨w₁, rfl⟩ := BraidWord.toBraid_surjective b₁
  obtain ⟨w₂, rfl⟩ := BraidWord.toBraid_surjective b₂
  rw [connectedSum_mk, ← BraidWord.toBraid_connectedSum, jonesPolynomial_mk, jonesPolynomial_mk,
    jonesPolynomial_mk, BraidWord.jonesPolynomial_closure_connectedSum]

/-- **Disjoint-union formula for the closed-braid Jones polynomial**: for arbitrary Markov braids
$\beta_1$ and $\beta_2$,
$V(\beta_1 \sqcup \beta_2) = -(T + T^{-1}) \cdot V(\beta_1) \cdot V(\beta_2)$ in
$\mathbb{Z}[T, T^{-1}]$. -/
@[simp, grind =]
theorem jonesPolynomial_disjointUnion (β₁ β₂ : MarkovBraid) :
    (β₁.disjointUnion β₂).jonesPolynomial =
      -(T 1 + T (-1)) * β₁.jonesPolynomial * β₂.jonesPolynomial := by
  rcases β₁ with ⟨n, b₁⟩
  rcases β₂ with ⟨m, b₂⟩
  obtain ⟨w₁, rfl⟩ := BraidWord.toBraid_surjective b₁
  obtain ⟨w₂, rfl⟩ := BraidWord.toBraid_surjective b₂
  rw [disjointUnion_mk, ← BraidWord.toBraid_disjointUnion, jonesPolynomial_mk, jonesPolynomial_mk,
    jonesPolynomial_mk, BraidWord.jonesPolynomial_closure_disjointUnion]

end MarkovBraid

end TauCeti
