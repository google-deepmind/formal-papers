module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.LinearAlgebra.Dual.Lemmas

import Mathlib.FieldTheory.Finiteness

/-!
# Subspace Flag Kneser Graphs, Grassmann Complementarity, and Projective Duality

This module develops the linear-algebraic, enumerative, and graph-theoretic foundations of nested
subspace flags $(A, B)$ (`Submodule.SubspaceFlag F V r s`, where $A \le B \le V$, $\dim_F A = r$,
and $\dim_F B = s$) and their opposite-incidence Kneser graphs
(`SimpleGraph.subspaceFlagKneserGraph F V r s`), together with projective Grassmann intersection,
hyperplane-avoidance, quotient-projection, and dual-space isomorphism APIs:

1. **Rank-one Gaussian binomial recurrences and geometric bounds**: additive and Horner step
   identities $\binom{k+1}{1}_q = q^k + \binom{k}{1}_q = q \binom{k}{1}_q + 1$, exact difference
   $\binom{k+1}{1}_q - \binom{k}{1}_q = q^k$, positivity, and real Euler-constant upper bound.
2. **Projective Grassmann intersection, quotient projection, and disjoint extensions**:
   correspondence order isomorphism `Submodule.quotPointEquiv` between subspaces containing $P$ and
   subspaces of $V / P$, codimension intersection bounds, opposite-flag span/point-intersection law
   in $(2n+1)$-dimensional space, hyperplane containment criterion from $(n+1)$-subspace
   non-disjointness, sharp existence characterizations for disjoint subspace extensions, and exact
   $q^n$ enumeration of $(n+1)$-dimensional extensions avoiding a hyperplane.
3. **Subspace flags, flag Kneser graphs, and projective duality**: canonical `@[ext]` structure
   `Submodule.SubspaceFlag F V r s`, subspace-interval equivalences, `Finite` instance, exact
   `Nat.card` formulas and uniform real $q$-power bounds, the opposite-flag Kneser graph
   `SimpleGraph.subspaceFlagKneserGraph F V r s` and its independent-set characterizations, and the
   canonical graph isomorphism `SimpleGraph.subspaceFlagKneserGraphIsoDual` between
   `subspaceFlagKneserGraph F V r s` and `subspaceFlagKneserGraph F (Module.Dual F V) r s` whenever
   $\dim_F V = r + s$.

## Main declarations

- **Rank-one `qBinom` API**: `qBinom_one_right_succ`, `qBinom_one_right_succ'`,
  `qBinom_one_right_sub`, `pow_le_qBinom_one_right`, `qBinom_one_right_pos`,
  `natCast_qBinom_one_right_le_qBinomConst_mul_pow`.
- **Quotient, Grassmann, and hyperplane subspace lemmas**: `Submodule.quotPointEquiv`,
  `Submodule.disjoint_map_mkQ_iff`, `Submodule.finrank_map_mkQ_eq`,
  `Submodule.finrank_quot_eq_of_finrank_one`, `Submodule.disjoint_of_finrank_eq_one_of_not_le`,
  `Submodule.finrank_sup_of_finrank_eq_one`, `Submodule.le_finrank_inf_of_add_le`,
  `Submodule.not_disjoint_of_finrank_lt_add`, `Submodule.finrank_inf_eq_one_of_disjoint`,
  `Submodule.exists_le_finrank_and_disjoint_and_sup_eq_of_finrank_one`,
  `Submodule.exists_le_finrank_and_disjoint_of_finrank_one`,
  `Submodule.le_hyperplane_of_forall_not_disjoint`,
  `Submodule.exists_le_and_finrank_eq_and_disjoint`,
  `Submodule.exists_le_and_finrank_eq_and_disjoint_iff`,
  `Submodule.exists_le_and_disjoint_of_not_le`, `Submodule.exists_le_and_disjoint_of_not_le_iff`,
  `Submodule.exists_finrank_le_and_disjoint`, `Submodule.exists_finrank_le_and_disjoint_iff`,
  `Submodule.natCard_finrank_eq_succ_and_le_and_not_le`,
  `Submodule.natCard_finrank_succ_and_le_and_not_le`.
- **Dual annihilator disjointness**: `Submodule.dualAnnihilator_sup_eq_top_iff_disjoint`,
  `Submodule.disjoint_dualAnnihilator_iff_sup_eq_top`,
  `Submodule.disjoint_dualAnnihilator_iff_disjoint_of_finrank_add_eq`.
- **Subspace flags & flag Kneser graphs**: `Submodule.SubspaceFlag`,
  `Submodule.SubspaceFlag.mk_lower`, `Submodule.SubspaceFlag.mk_upper`,
  `Submodule.SubspaceFlag.toProdEquiv`, `Submodule.SubspaceFlag.upperLeEquiv`,
  `Submodule.SubspaceFlag.lowerGeEquiv`, `Submodule.SubspaceFlag.natCard_upper_eq`,
  `Submodule.SubspaceFlag.natCard_lower_eq`, `Submodule.SubspaceFlag.natCard_eq`,
  `Submodule.SubspaceFlag.natCard_upper_le`, `Submodule.SubspaceFlag.natCard_le_lower`,
  `Submodule.SubspaceFlag.natCast_pow_le_natCard`,
  `Submodule.SubspaceFlag.natCast_natCard_le_qBinomConst_sq_mul_pow`,
  `Submodule.SubspaceFlag.dual`, `Submodule.SubspaceFlag.codual`,
  `Submodule.SubspaceFlag.dualEquiv`, `Submodule.SubspaceFlag.disjoint_dualAnnihilator_iff`,
  `SimpleGraph.subspaceFlagKneserGraph`, `SimpleGraph.subspaceFlagKneserGraph_adj`,
  `SimpleGraph.subspaceFlagKneserGraph_adj_iff`,
  `SimpleGraph.subspaceFlagKneserGraph_adj_iff_disjoint`,
  `SimpleGraph.isIndepSet_subspaceFlagKneserGraph_iff`,
  `SimpleGraph.isIndepSet_subspaceFlagKneserGraph_iff_forall`,
  `SimpleGraph.subspaceFlagKneserGraphIsoDual`, `SimpleGraph.isIndepSet_image_dual_iff`,
  `SimpleGraph.maximal_isIndepSet_image_dual_iff`,
  `SimpleGraph.exists_adj_subspaceFlagKneserGraph_fin_three_rat`,
  `SimpleGraph.exists_ne_and_not_adj_subspaceFlagKneserGraph_fin_three_rat`.

## References

* Philipp Heering, *Cocliques in the Kneser graph on $(n-1,n)$-flags of PG$(2n,q)$*,
  arXiv:2603.09769 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Rank-One Gaussian Binomial Recurrences and Geometric Bounds -/

section QBinomOneRightSemiring

variable {R : Type*} [Semiring R]

/-- Leading-power step identity for rank-one Gaussian $q$-binomial coefficients over any semiring
$R$: $\binom{k+1}{1}_q = q^k + \binom{k}{1}_q$. -/
theorem qBinom_one_right_succ (q : R) (k : ℕ) : qBinom q (k + 1) 1 = q ^ k + qBinom q k 1 := by
  simpa using qBinom_succ_succ_dual q k 0

/-- Horner step identity for rank-one Gaussian $q$-binomial coefficients over any semiring $R$:
$\binom{k+1}{1}_q = q \binom{k}{1}_q + 1$. -/
theorem qBinom_one_right_succ' (q : R) (k : ℕ) : qBinom q (k + 1) 1 = q * qBinom q k 1 + 1 := by
  simpa using qBinom_succ_succ q k 0

end QBinomOneRightSemiring

section QBinomOneRightNat

/-- Difference identity for natural-number rank-one Gaussian $q$-binomial coefficients:
$\binom{k+1}{1}_q - \binom{k}{1}_q = q^k$. -/
theorem qBinom_one_right_sub (q k : ℕ) : qBinom q (k + 1) 1 - qBinom q k 1 = q ^ k := by
  rw [qBinom_one_right_succ, Nat.add_sub_cancel_right]

/-- Leading-term lower bound for natural-number rank-one Gaussian $q$-binomial coefficients:
$q^k \le \binom{k+1}{1}_q$. -/
theorem pow_le_qBinom_one_right (q k : ℕ) : q ^ k ≤ qBinom q (k + 1) 1 := by
  rw [qBinom_one_right_succ]; exact Nat.le_add_right (q ^ k) (qBinom q k 1)

/-- For all $q, k \in \mathbb{N}$ with $0 < k$, the rank-one Gaussian $q$-binomial coefficient
$\binom{k}{1}_q$ is strictly positive. -/
theorem qBinom_one_right_pos {q k : ℕ} (hk : 0 < k) : 0 < qBinom q k 1 :=
  Nat.qBinom_pos q hk

/-- Real-cast upper bound on rank-one Gaussian $q$-binomial coefficients via the Euler reciprocal
constant: for $q \ge 2$ and $1 \le k$, $\binom{k}{1}_q \le C_q \, q^{k-1}$. -/
theorem natCast_qBinom_one_right_le_qBinomConst_mul_pow {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    ((qBinom q k 1 : ℕ) : ℝ) ≤ qBinomConst (q : ℝ) * (q : ℝ) ^ (k - 1) := by
  simpa [one_mul] using natCast_qBinom_le_qBinomConst_mul_pow hq hk

end QBinomOneRightNat

/-! ### 2. Quotient Correspondence, Grassmann Intersection, and Hyperplane Lemmas -/

namespace Submodule

section QuotientCorrespondence

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Order isomorphism `{U : Submodule R M // P ≤ U} ≃o Submodule R (M ⧸ P)` sending a submodule
$U \ge P$ to its quotient image $U / P$ (`U.map P.mkQ`) and a submodule $W \le M / P$ to its
preimage `W.comap P.mkQ`. -/
def quotPointEquiv (P : Submodule R M) : {U : Submodule R M // P ≤ U} ≃o Submodule R (M ⧸ P) :=
  (comapMkQRelIso P).symm

/-- Definitional unfolding of `Submodule.quotPointEquiv` as `(comapMkQRelIso P).symm`. -/
theorem quotPointEquiv_def (P : Submodule R M) : quotPointEquiv P = (comapMkQRelIso P).symm := rfl

@[simp, grind =]
theorem quotPointEquiv_apply (P : Submodule R M) (U : {U : Submodule R M // P ≤ U}) :
    quotPointEquiv P U = U.val.map P.mkQ := rfl

@[simp, grind =]
theorem coe_quotPointEquiv_symm_apply (P : Submodule R M) (W : Submodule R (M ⧸ P)) :
    ((quotPointEquiv P).symm W : Submodule R M) = W.comap P.mkQ := rfl

/-- Two submodules $U_1, U_2 \ge P$ project to disjoint submodules in $M / P$ if and only if their
intersection equals $P$. -/
theorem disjoint_map_mkQ_iff {P U₁ U₂ : Submodule R M} (hU₁ : P ≤ U₁) (hU₂ : P ≤ U₂) :
    Disjoint (U₁.map P.mkQ) (U₂.map P.mkQ) ↔ U₁ ⊓ U₂ = P := by
  rw [disjoint_iff]
  refine ⟨fun h ↦ le_antisymm (fun x hx ↦ ?_) (le_inf hU₁ hU₂), fun h ↦ eq_bot_iff.mpr ?_⟩
  · have hxQ : P.mkQ x ∈ U₁.map P.mkQ ⊓ U₂.map P.mkQ :=
      ⟨mem_map_of_mem hx.1, mem_map_of_mem hx.2⟩
    rwa [h, mem_bot, ← LinearMap.mem_ker, ker_mkQ] at hxQ
  · rintro y ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, hu⟩⟩
    have hdiff : u₁ - u₂ ∈ P := by rw [← ker_mkQ P, LinearMap.mem_ker, map_sub, hu, sub_self]
    have hu₁₂ : u₁ ∈ U₁ ⊓ U₂ := ⟨hu₁, by simpa using add_mem (hU₂ hdiff) hu₂⟩
    rw [h, ← ker_mkQ P, LinearMap.mem_ker] at hu₁₂
    rw [mem_bot, hu₁₂]

end QuotientCorrespondence

section DivisionRingPointAndQuotient

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- For a finite-dimensional subspace $U \le V$ over a division ring $F$ containing $P \le U$,
the quotient image $U / P \le V / P$ has dimension $\dim_F U - \dim_F P$. -/
theorem finrank_map_mkQ_eq {P U : Submodule F V} [Module.Finite F U] (hPU : P ≤ U) :
    Module.finrank F ↥(U.map P.mkQ) = Module.finrank F U - Module.finrank F P := by
  let f : U →ₗ[F] V ⧸ P := P.mkQ.comp U.subtype
  have hrange : LinearMap.range f = U.map P.mkQ := by rw [LinearMap.range_comp, range_subtype]
  have hker : Module.finrank F (LinearMap.ker f) = Module.finrank F P := by
    rw [LinearMap.ker_comp, ker_mkQ]
    exact (comapSubtypeEquivOfLe hPU).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker] at hrn
  omega

/-- Over a division ring $F$, if $V$ is finite-dimensional and $\dim_F P = 1$, then
$\dim_F (V / P) = \dim_F V - 1$. -/
theorem finrank_quot_eq_of_finrank_one [FiniteDimensional F V] {P : Submodule F V}
    (hP : Module.finrank F P = 1) :
    Module.finrank F (V ⧸ P) = Module.finrank F V - 1 := by
  have h := P.finrank_quotient_add_finrank; rw [hP] at h; omega

/-- Over any division ring $F$, a $1$-dimensional subspace $P \le V$ not contained in $U \le V$ is
disjoint from $U$. -/
theorem disjoint_of_finrank_eq_one_of_not_le {U P : Submodule F V}
    (hP : Module.finrank F P = 1) (hPU : ¬ P ≤ U) : Disjoint U P := by
  have : FiniteDimensional F P := Module.finite_of_finrank_eq_succ hP
  have hlt : U ⊓ P < P := lt_of_le_of_ne inf_le_right fun heq ↦ hPU (inf_eq_right.mp heq)
  have hdim : Module.finrank F ↥(U ⊓ P) < 1 := hP ▸ Submodule.finrank_lt_finrank_of_lt hlt
  exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp hdim))

/-- Over any division ring $F$, if $U \le V$ is finite-dimensional, $\dim_F P = 1$, and
$P \not\le U$, then $\dim_F (U \sqcup P) = \dim_F U + 1$. -/
theorem finrank_sup_of_finrank_eq_one {U P : Submodule F V} [Module.Finite F U]
    (hP : Module.finrank F P = 1) (hPU : ¬ P ≤ U) :
    Module.finrank F ↥(U ⊔ P) = Module.finrank F U + 1 := by
  have : FiniteDimensional F P := Module.finite_of_finrank_eq_succ hP
  have hdisj : Disjoint U P := disjoint_of_finrank_eq_one_of_not_le hP hPU
  have hgrass := finrank_sup_add_finrank_inf_eq U P
  rwa [hdisj.eq_bot, finrank_bot, add_zero, hP] at hgrass

/-- Over a division ring $F$, if $P \le B \le V$ satisfy $\dim_F P = 1$ and $\dim_F B = n + 1$,
there exists an $n$-dimensional complement $A \le B$ of $P$ inside $B$ ($A \sqcap P = \bot$ and
$A \sqcup P = B$). -/
theorem exists_le_finrank_and_disjoint_and_sup_eq_of_finrank_one {P B : Submodule F V} {n : ℕ}
    (hPB : P ≤ B) (hP : Module.finrank F P = 1) (hB : Module.finrank F B = n + 1) :
    ∃ A ≤ B, Module.finrank F A = n ∧ Disjoint A P ∧ A ⊔ P = B := by
  have : FiniteDimensional F B := Module.finite_of_finrank_eq_succ hB
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (P.comap B.subtype)
  refine ⟨C.map B.subtype, map_subtype_le B C, ?_, ?_, ?_⟩
  · have hCB : Module.finrank F ↥(C.map B.subtype) = Module.finrank F C :=
      (equivMapOfInjective B.subtype B.injective_subtype C).symm.finrank_eq
    have hPB' : Module.finrank F ↥(P.comap B.subtype) = 1 :=
      (comapSubtypeEquivOfLe hPB).finrank_eq.trans hP
    have hsum := finrank_sup_add_finrank_inf_eq (P.comap B.subtype) C
    rw [hC.codisjoint.eq_top, hC.disjoint.eq_bot, finrank_top, finrank_bot, add_zero, hB, hPB']
      at hsum
    omega
  · rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨⟨c, hc, rfl⟩, hxP⟩
    have hc0 : c = 0 := hC.disjoint.le_bot ⟨hxP, hc⟩
    simp [hc0]
  · refine le_antisymm (sup_le (map_subtype_le B C) hPB) fun x hxB ↦ ?_
    have htop : (⟨x, hxB⟩ : B) ∈ P.comap B.subtype ⊔ C := by
      rw [hC.codisjoint.eq_top]; exact mem_top
    obtain ⟨u, huP, w, hwC, huw⟩ := mem_sup.mp htop
    have hx_eq : x = (w : V) + (u : V) := by
      simpa [add_comm] using (congr_arg Subtype.val huw).symm
    rw [hx_eq]
    exact add_mem (mem_sup_left (mem_map_of_mem hwC)) (mem_sup_right huP)

/-- Over a division ring $F$, for any subspaces $P, B \le V$ with $\dim_F P = 1$ and
$\dim_F B = n + 1$, there exists an $n$-dimensional subspace $A \le B$ disjoint from $P$. -/
theorem exists_le_finrank_and_disjoint_of_finrank_one {P B : Submodule F V} {n : ℕ}
    (hP : Module.finrank F P = 1) (hB : Module.finrank F B = n + 1) :
    ∃ A ≤ B, Module.finrank F A = n ∧ Disjoint A P := by
  by_cases hPB : P ≤ B
  · obtain ⟨A, hAB, hdimA, hdisj, -⟩ :=
      exists_le_finrank_and_disjoint_and_sup_eq_of_finrank_one hPB hP hB
    exact ⟨A, hAB, hdimA, hdisj⟩
  · have : FiniteDimensional F B := Module.finite_of_finrank_eq_succ hB
    have hdisjBP : Disjoint B P := disjoint_of_finrank_eq_one_of_not_le hP hPB
    obtain ⟨U, -, hdimU⟩ := exists_le_and_finrank_eq (⊤ : Submodule F B) (h := n)
      (by rw [finrank_top, hB]; exact Nat.le_succ n)
    exact ⟨U.map B.subtype, map_subtype_le B U,
      (equivMapOfInjective B.subtype B.injective_subtype U).symm.finrank_eq.trans hdimU,
      hdisjBP.mono_left (map_subtype_le B U)⟩

end DivisionRingPointAndQuotient

section GrassmannAndHyperplane

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Grassmann codimension lower bound: if $\dim_F V + d \le \dim_F A + \dim_F B$, then
$d \le \dim_F (A \sqcap B)$. -/
theorem le_finrank_inf_of_add_le {A B : Submodule F V} {d : ℕ}
    (h : Module.finrank F V + d ≤ Module.finrank F A + Module.finrank F B) :
    d ≤ Module.finrank F ↥(A ⊓ B) := by
  have hgrass := finrank_sup_add_finrank_inf_eq A B
  have hsup := Submodule.finrank_le (A ⊔ B)
  omega

/-- In a finite-dimensional vector space $V$ over a division ring $F$, two subspaces $A, B \le V$
with $\dim_F V < \dim_F A + \dim_F B$ cannot be disjoint. -/
theorem not_disjoint_of_finrank_lt_add {A B : Submodule F V}
    (h : Module.finrank F V < Module.finrank F A + Module.finrank F B) : ¬ Disjoint A B :=
  fun hdisj ↦ not_le_of_gt h (finrank_add_finrank_le_of_disjoint hdisj)

/-- In a $(2n+1)$-dimensional vector space $V$, if $\dim_F A = n$, $\dim_F B = \dim_F B' = n + 1$,
$A \le B$, and $A \sqcap B' = \bot$, then $B \sqcup B' = \top$ and $\dim_F (B \sqcap B') = 1$. -/
theorem finrank_inf_eq_one_of_disjoint {A B B' : Submodule F V} {n : ℕ}
    (hV : Module.finrank F V = 2 * n + 1) (hA : Module.finrank F A = n)
    (hB : Module.finrank F B = n + 1) (hB' : Module.finrank F B' = n + 1)
    (hAB : A ≤ B) (hdisj : Disjoint A B') :
    B ⊔ B' = ⊤ ∧ Module.finrank F ↥(B ⊓ B') = 1 := by
  have hAB'_top : A ⊔ B' = ⊤ := eq_top_of_disjoint A B' (by omega) hdisj
  have hBB'_top : B ⊔ B' = ⊤ := top_unique (hAB'_top ▸ sup_le_sup_right hAB B')
  have hgrass := finrank_sup_add_finrank_inf_eq B B'
  rw [hBB'_top, finrank_top, hV, hB, hB'] at hgrass
  exact ⟨hBB'_top, by omega⟩

/-- Hyperplane containment criterion in $(2n+1)$-dimensional space: if $\dim_F V = 2n + 1$,
$\dim_F H = 2n$, $\dim_F A = n$, and every $(n+1)$-dimensional subspace $B' \le H$ meets $A$
nontrivially, then $A \le H$. -/
theorem le_hyperplane_of_forall_not_disjoint {H A : Submodule F V} {n : ℕ}
    (hV : Module.finrank F V = 2 * n + 1) (hH : Module.finrank F H = 2 * n)
    (hA : Module.finrank F A = n)
    (hdisj : ∀ B' ≤ H, Module.finrank F B' = n + 1 → ¬ Disjoint A B') : A ≤ H := by
  by_contra hnot
  have hn : 1 ≤ n := by
    rcases eq_or_ne n 0 with rfl | hn0
    · exact absurd (bot_le (a := H)) (by rwa [Submodule.finrank_eq_zero.mp hA] at hnot)
    · omega
  have hlt : H < A ⊔ H := lt_of_le_of_ne le_sup_right fun heq ↦ hnot (le_sup_left.trans_eq heq.symm)
  have hsup_gt : 2 * n < Module.finrank F ↥(A ⊔ H) := hH ▸ Submodule.finrank_lt_finrank_of_lt hlt
  have hsup_le : Module.finrank F ↥(A ⊔ H) ≤ 2 * n + 1 := hV ▸ Submodule.finrank_le (A ⊔ H)
  have hgrass := finrank_sup_add_finrank_inf_eq A H
  have hinf_dim : Module.finrank F ↥(A ⊓ H) = n - 1 := by omega
  obtain ⟨B', hdimB', hB'inf⟩ := exists_finrank_eq_add_and_inf_eq
    ((A ⊓ H).comap H.subtype) ⊥ bot_le (d := n + 1) (by
      have hw : Module.finrank F ↥((A ⊓ H).comap H.subtype) = n - 1 :=
        (comapSubtypeEquivOfLe (inf_le_right : A ⊓ H ≤ H)).finrank_eq.trans hinf_dim
      rw [hH, hw]; omega)
  rw [finrank_bot, zero_add] at hdimB'
  refine hdisj (B'.map H.subtype) (map_subtype_le H B')
    ((equivMapOfInjective H.subtype H.injective_subtype B').symm.finrank_eq.trans hdimB') ?_
  rw [disjoint_iff, eq_bot_iff]
  rintro x ⟨hxA, b, hbB', rfl⟩
  have hb0 : b = 0 := by
    have hb_mem : b ∈ B' ⊓ (A ⊓ H).comap H.subtype := ⟨hbB', hxA, b.property⟩
    rwa [hB'inf, mem_bot] at hb_mem
  simp [hb0]

/-- Given subspaces $P, A \le V$ with $A \sqcap P = \bot$, $\dim_F P \le r$, and
$\dim_F A + r \le \dim_F V$, there exists an $r$-dimensional subspace $B \ge P$ disjoint from
$A$. -/
theorem exists_le_and_finrank_eq_and_disjoint {P A : Submodule F V} {r : ℕ}
    (hdisj : Disjoint A P) (hr : Module.finrank F P ≤ r)
    (hdim : Module.finrank F A + r ≤ Module.finrank F V) :
    ∃ B : Submodule F V, P ≤ B ∧ Module.finrank F B = r ∧ Disjoint A B := by
  suffices hstep : ∀ d : ℕ, Module.finrank F A + (Module.finrank F P + d) ≤ Module.finrank F V →
      ∃ B : Submodule F V, P ≤ B ∧ Module.finrank F B = Module.finrank F P + d ∧ Disjoint A B by
    obtain ⟨B, hPB, hB, hAB⟩ := hstep (r - Module.finrank F P) (by omega)
    exact ⟨B, hPB, by omega, hAB⟩
  intro d
  induction d with
  | zero => exact fun _ ↦ ⟨P, le_rfl, (Nat.add_zero _).symm, hdisj⟩
  | succ d ih =>
    intro hd
    obtain ⟨B, hPB, hB, hAB⟩ := ih (by omega)
    have hsup_dim : Module.finrank F ↥(B ⊔ A) = Module.finrank F P + d + Module.finrank F A := by
      have hgrass := finrank_sup_add_finrank_inf_eq B A
      rwa [hAB.symm.eq_bot, finrank_bot, add_zero, hB] at hgrass
    have hnot_top : ¬ (⊤ : Submodule F V) ≤ B ⊔ A := fun htop ↦ by
      have hle := finrank_mono htop; rw [finrank_top, hsup_dim] at hle; omega
    obtain ⟨v, -, hv⟩ := not_le_iff_exists_mem_notMem.mp hnot_top
    refine ⟨B ⊔ F ∙ v, hPB.trans le_sup_left, ?_, ?_⟩
    · rw [finrank_sup_span_singleton (fun hvB ↦ hv (mem_sup_left hvB)), hB, add_assoc]
    · rw [disjoint_comm, disjoint_iff, sup_span_singleton_inf_eq_of_notMem_sup hv]
      exact hAB.symm.eq_bot

/-- Exact dimension and disjointness characterization for the existence of an $r$-dimensional
subspace $B \ge P$ disjoint from $A$. -/
theorem exists_le_and_finrank_eq_and_disjoint_iff {P A : Submodule F V} {r : ℕ} :
    (∃ B : Submodule F V, P ≤ B ∧ Module.finrank F B = r ∧ Disjoint A B) ↔
      Disjoint A P ∧ Module.finrank F P ≤ r ∧ Module.finrank F A + r ≤ Module.finrank F V := by
  refine ⟨?_, fun ⟨hdisj, hr, hdim⟩ ↦ exists_le_and_finrank_eq_and_disjoint hdisj hr hdim⟩
  rintro ⟨B, hPB, rfl, hAB⟩
  exact ⟨hAB.mono_right hPB, finrank_mono hPB, finrank_add_finrank_le_of_disjoint hAB⟩

/-- If $\dim_F P = 1$, $P \not\le A$, and $\dim_F A + 1 < \dim_F V$, there exists a subspace
$B \ge A$ of dimension $\dim_F A + 1$ disjoint from $P$. -/
theorem exists_le_and_disjoint_of_not_le {P A : Submodule F V}
    (hP : Module.finrank F P = 1) (hPA : ¬ P ≤ A)
    (hdim : Module.finrank F A + 1 < Module.finrank F V) :
    ∃ B : Submodule F V, A ≤ B ∧ Module.finrank F B = Module.finrank F A + 1 ∧ Disjoint P B :=
  exists_le_and_finrank_eq_and_disjoint
    (disjoint_of_finrank_eq_one_of_not_le hP hPA).symm (Nat.le_succ _) (by omega)

/-- Exact characterization: when $\dim_F P = 1$ and $P \not\le A$, a subspace $B \ge A$ of
dimension $\dim_F A + 1$ disjoint from $P$ exists if and only if $\dim_F A + 1 < \dim_F V$. -/
theorem exists_le_and_disjoint_of_not_le_iff {P A : Submodule F V}
    (hP : Module.finrank F P = 1) (hPA : ¬ P ≤ A) :
    (∃ B : Submodule F V, A ≤ B ∧ Module.finrank F B = Module.finrank F A + 1 ∧ Disjoint P B) ↔
      Module.finrank F A + 1 < Module.finrank F V := by
  rw [exists_le_and_finrank_eq_and_disjoint_iff, hP]
  exact ⟨fun ⟨_, _, h⟩ ↦ by omega, fun h ↦
    ⟨(disjoint_of_finrank_eq_one_of_not_le hP hPA).symm, Nat.le_succ _, by omega⟩⟩

/-- If $\dim_F P = 1$, $P \not\le A$, $1 \le r$, and $\dim_F A + r \le \dim_F V$, there exists an
$r$-dimensional subspace $B \ge P$ disjoint from $A$. -/
theorem exists_finrank_le_and_disjoint {P A : Submodule F V} {r : ℕ}
    (hP : Module.finrank F P = 1) (hPA : ¬ P ≤ A) (hr : 1 ≤ r)
    (hdim : Module.finrank F A + r ≤ Module.finrank F V) :
    ∃ B : Submodule F V, P ≤ B ∧ Module.finrank F B = r ∧ Disjoint A B :=
  exists_le_and_finrank_eq_and_disjoint (disjoint_of_finrank_eq_one_of_not_le hP hPA)
    (hP.symm ▸ hr) hdim

/-- Exact characterization: when $\dim_F P = 1$, an $r$-dimensional subspace $B \ge P$ disjoint
from $A$ exists if and only if $P \not\le A$, $1 \le r$, and $\dim_F A + r \le \dim_F V$. -/
theorem exists_finrank_le_and_disjoint_iff {P A : Submodule F V} {r : ℕ}
    (hP : Module.finrank F P = 1) :
    (∃ B : Submodule F V, P ≤ B ∧ Module.finrank F B = r ∧ Disjoint A B) ↔
      ¬ P ≤ A ∧ 1 ≤ r ∧ Module.finrank F A + r ≤ Module.finrank F V := by
  rw [exists_le_and_finrank_eq_and_disjoint_iff, hP]
  refine ⟨fun ⟨hdisj, hr, hdim⟩ ↦ ⟨fun hPA ↦ ?_, hr, hdim⟩,
    fun ⟨hPA, hr, hdim⟩ ↦ ⟨disjoint_of_finrank_eq_one_of_not_le hP hPA, hr, hdim⟩⟩
  have hbot : P = ⊥ := le_bot_iff.mp fun x hx ↦ hdisj.le_bot ⟨hPA hx, hx⟩
  rw [hbot, finrank_bot] at hP
  exact Nat.zero_ne_one hP

end GrassmannAndHyperplane

section HyperplaneExtensionCount

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Over a finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\,F$, for nested subspaces
$A \le H \le V$ where $H$ is a hyperplane ($\dim_F V = \dim_F H + 1$), the number of subspaces
$B \ge A$ of dimension $\dim_F A + 1$ with $B \not\le H$ is $q^{\dim_F H - \dim_F A}$. -/
theorem natCard_finrank_eq_succ_and_le_and_not_le {H A : Submodule F V}
    (hH : Module.finrank F V = Module.finrank F H + 1) (hAH : A ≤ H) :
    Nat.card
      {B : Submodule F V // Module.finrank F B = Module.finrank F A + 1 ∧ A ≤ B ∧ ¬ B ≤ H} =
      (Nat.card F) ^ (Module.finrank F H - Module.finrank F A) := by
  have : Finite V := Module.finite_of_finite F
  classical
  let S := {B : Submodule F V // A ≤ B ∧ B ≤ ⊤ ∧ Module.finrank F B = Module.finrank F A + 1}
  have hS : Nat.card S = qBinom (Nat.card F) (Module.finrank F H - Module.finrank F A + 1) 1 := by
    have hle : Module.finrank F A ≤ Module.finrank F H := finrank_mono hAH
    have htop := natCard_le_and_le_and_finrank_eq (le_top : A ≤ ⊤) 1
    have hsub : Module.finrank F (⊤ : Submodule F V) - Module.finrank F A =
        Module.finrank F H - Module.finrank F A + 1 := by rw [finrank_top]; omega
    rwa [hsub] at htop
  have hleH : Nat.card {x : S // x.val ≤ H} =
      qBinom (Nat.card F) (Module.finrank F H - Module.finrank F A) 1 := by
    rw [← natCard_le_and_le_and_finrank_eq hAH 1]
    exact Nat.card_congr
      { toFun := fun x ↦ ⟨x.val.val, x.val.property.1, x.property, x.val.property.2.2⟩
        invFun := fun y ↦ ⟨⟨y.val, y.property.1, le_top, y.property.2.2⟩, y.property.2.1⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hnotH : Nat.card {x : S // ¬ x.val ≤ H} = Nat.card
      {B : Submodule F V // Module.finrank F B = Module.finrank F A + 1 ∧ A ≤ B ∧ ¬ B ≤ H} :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨x.val.val, x.val.property.2.2, x.val.property.1, x.property⟩
        invFun := fun y ↦ ⟨⟨y.val, y.property.2.1, le_top, y.property.1⟩, y.property.2.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hsum : Nat.card {x : S // x.val ≤ H} + Nat.card {x : S // ¬ x.val ≤ H} = Nat.card S := by
    rw [← Nat.card_sum]; exact Nat.card_congr (Equiv.sumCompl (fun x : S ↦ x.val ≤ H))
  rw [hleH, hnotH, hS, qBinom_one_right_succ] at hsum
  omega

/-- Over a finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\,F$, if
$\dim_F V = 2n + 1$, $\dim_F H = 2n$, $A \le H$, and $\dim_F A = n$, then the number of
$(n+1)$-dimensional subspaces $B \ge A$ with $B \not\le H$ equals $q^n$. -/
theorem natCard_finrank_succ_and_le_and_not_le {H A : Submodule F V} {n : ℕ}
    (hV : Module.finrank F V = 2 * n + 1) (hH : Module.finrank F H = 2 * n)
    (hAH : A ≤ H) (hA : Module.finrank F A = n) :
    Nat.card {B : Submodule F V // Module.finrank F B = n + 1 ∧ A ≤ B ∧ ¬ B ≤ H} =
      (Nat.card F) ^ n := by
  have h := natCard_finrank_eq_succ_and_le_and_not_le (H := H) (A := A) (by omega) hAH
  rwa [hA, hH, (by omega : 2 * n - n = n)] at h

end HyperplaneExtensionCount

section DualAnnihilatorDisjoint

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Over any field $F$, the dual annihilators of two subspaces $U, W \le V$ span $V^*$ if and only
if $U$ and $W$ are disjoint. -/
theorem dualAnnihilator_sup_eq_top_iff_disjoint {U W : Submodule F V} :
    U.dualAnnihilator ⊔ W.dualAnnihilator = ⊤ ↔ Disjoint U W := by
  rw [← _root_.Subspace.dualAnnihilator_inf_eq, dualAnnihilator_eq_top_iff, disjoint_iff]

/-- Over any field $F$, the dual annihilators of two subspaces $U, W \le V$ are disjoint in $V^*$
if and only if $U \sqcup W = \top$. -/
theorem disjoint_dualAnnihilator_iff_sup_eq_top {U W : Submodule F V} :
    Disjoint U.dualAnnihilator W.dualAnnihilator ↔ U ⊔ W = ⊤ := by
  rw [disjoint_iff, ← dualAnnihilator_sup_eq, dualAnnihilator_eq_bot_iff]

/-- In a finite-dimensional vector space $V$ over a field $F$, if $\dim_F U + \dim_F W = \dim_F V$,
then $U^\circ$ and $W^\circ$ are disjoint in $V^*$ if and only if $U$ and $W$ are disjoint in
$V$. -/
theorem disjoint_dualAnnihilator_iff_disjoint_of_finrank_add_eq [FiniteDimensional F V]
    {U W : Submodule F V} (hdim : Module.finrank F U + Module.finrank F W = Module.finrank F V) :
    Disjoint U.dualAnnihilator W.dualAnnihilator ↔ Disjoint U W := by
  rw [disjoint_dualAnnihilator_iff_sup_eq_top, eq_top_iff_finrank_eq, disjoint_iff,
    ← Submodule.finrank_eq_zero]
  have hgrass := finrank_sup_add_finrank_inf_eq U W
  omega

end DualAnnihilatorDisjoint

/-! ### 3. Subspace Flags, Enumeration, and Dual Equivalences -/

/-- An $(r, s)$-subspace flag in a left $F$-vector space $V$, consisting of nested subspaces
`lower ≤ upper` of $F$-dimensions $r$ and $s$, respectively (in projective dimension, an
$(r - 1, s - 1)$-flag in $\mathbb{P}_F(V)$). -/
@[ext]
structure SubspaceFlag (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V]
    (r s : ℕ) where
  /-- The lower ($r$-dimensional) subspace of the flag. -/
  lower : Submodule F V
  /-- The upper ($s$-dimensional) subspace of the flag. -/
  upper : Submodule F V
  /-- The lower subspace has $F$-dimension $r$. -/
  finrank_lower : Module.finrank F lower = r
  /-- The upper subspace has $F$-dimension $s$. -/
  finrank_upper : Module.finrank F upper = s
  /-- Incidence (`lower ≤ upper`) between the lower and upper subspaces. -/
  lower_le_upper : lower ≤ upper

namespace SubspaceFlag

section Basic

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] {r s : ℕ}

attribute [simp] finrank_lower finrank_upper

/-- Projection of the lower subspace from `SubspaceFlag.mk`. -/
theorem mk_lower (A B : Submodule F V) (hA : Module.finrank F A = r)
    (hB : Module.finrank F B = s) (hAB : A ≤ B) :
    (SubspaceFlag.mk A B hA hB hAB).lower = A := rfl

/-- Projection of the upper subspace from `SubspaceFlag.mk`. -/
theorem mk_upper (A B : Submodule F V) (hA : Module.finrank F A = r)
    (hB : Module.finrank F B = s) (hAB : A ≤ B) :
    (SubspaceFlag.mk A B hA hB hAB).upper = B := rfl

/-- Canonical equivalence between `SubspaceFlag F V r s` and the subtype of pairs
`(A, B) : Submodule F V × Submodule F V` satisfying `finrank A = r`, `finrank B = s`, and
`A ≤ B`. -/
def toProdEquiv : SubspaceFlag F V r s ≃
    {p : Submodule F V × Submodule F V //
      Module.finrank F p.1 = r ∧ Module.finrank F p.2 = s ∧ p.1 ≤ p.2} where
  toFun x := ⟨(x.lower, x.upper), x.finrank_lower, x.finrank_upper, x.lower_le_upper⟩
  invFun p := ⟨p.val.1, p.val.2, p.property.1, p.property.2.1, p.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `SubspaceFlag.toProdEquiv` on underlying pairs. -/
theorem toProdEquiv_def (x : SubspaceFlag F V r s) :
    (x.toProdEquiv : Submodule F V × Submodule F V) = (x.lower, x.upper) := rfl

@[simp, grind =] theorem coe_toProdEquiv_apply (x : SubspaceFlag F V r s) :
    (x.toProdEquiv : Submodule F V × Submodule F V) = (x.lower, x.upper) := rfl

@[simp, grind =] theorem toProdEquiv_symm_lower
    (p : {p : Submodule F V × Submodule F V //
      Module.finrank F p.1 = r ∧ Module.finrank F p.2 = s ∧ p.1 ≤ p.2}) :
    (toProdEquiv.symm p).lower = p.val.1 := rfl

@[simp, grind =] theorem toProdEquiv_symm_upper
    (p : {p : Submodule F V × Submodule F V //
      Module.finrank F p.1 = r ∧ Module.finrank F p.2 = s ∧ p.1 ≤ p.2}) :
    (toProdEquiv.symm p).upper = p.val.2 := rfl

/-- Canonical equivalence between $(r, s)$-flags of $V$ whose upper subspace is contained in
$U \le V$ and $(r, s)$-flags of the subspace $U$ itself. -/
def upperLeEquiv (U : Submodule F V) (r s : ℕ) :
    {x : SubspaceFlag F V r s // x.upper ≤ U} ≃ SubspaceFlag F U r s where
  toFun x :=
    { lower := x.val.lower.comap U.subtype
      upper := x.val.upper.comap U.subtype
      finrank_lower :=
        (comapSubtypeEquivOfLe
            (x.val.lower_le_upper.trans x.property)).finrank_eq.trans x.val.finrank_lower
      finrank_upper := (comapSubtypeEquivOfLe x.property).finrank_eq.trans x.val.finrank_upper
      lower_le_upper := comap_mono x.val.lower_le_upper }
  invFun y :=
    ⟨{ lower := y.lower.map U.subtype
       upper := y.upper.map U.subtype
       finrank_lower := (equivMapOfInjective U.subtype U.injective_subtype y.lower).symm.finrank_eq
         |>.trans y.finrank_lower
       finrank_upper := (equivMapOfInjective U.subtype U.injective_subtype y.upper).symm.finrank_eq
         |>.trans y.finrank_upper
       lower_le_upper := map_mono y.lower_le_upper },
     map_subtype_le U y.upper⟩
  left_inv x := Subtype.ext <| SubspaceFlag.ext
    ((map_comap_subtype U x.val.lower).trans (inf_eq_right.mpr
        (x.val.lower_le_upper.trans x.property)))
    ((map_comap_subtype U x.val.upper).trans (inf_eq_right.mpr x.property))
  right_inv y := SubspaceFlag.ext
    (comap_map_eq_of_injective U.injective_subtype y.lower)
    (comap_map_eq_of_injective U.injective_subtype y.upper)

/-- Definitional unfolding of `SubspaceFlag.upperLeEquiv` on lower and upper subspaces. -/
theorem upperLeEquiv_def (U : Submodule F V) (x : {x : SubspaceFlag F V r s // x.upper ≤ U}) :
    (upperLeEquiv U r s x).lower = x.val.lower.comap U.subtype ∧
      (upperLeEquiv U r s x).upper = x.val.upper.comap U.subtype := ⟨rfl, rfl⟩

@[simp, grind =] theorem upperLeEquiv_lower (U : Submodule F V)
    (x : {x : SubspaceFlag F V r s // x.upper ≤ U}) :
    (upperLeEquiv U r s x).lower = x.val.lower.comap U.subtype := rfl

@[simp, grind =] theorem upperLeEquiv_upper (U : Submodule F V)
    (x : {x : SubspaceFlag F V r s // x.upper ≤ U}) :
    (upperLeEquiv U r s x).upper = x.val.upper.comap U.subtype := rfl

@[simp, grind =] theorem coe_upperLeEquiv_symm_lower (U : Submodule F V)
    (y : SubspaceFlag F U r s) :
    ((upperLeEquiv U r s).symm y : SubspaceFlag F V r s).lower = y.lower.map U.subtype := rfl

@[simp, grind =] theorem coe_upperLeEquiv_symm_upper (U : Submodule F V)
    (y : SubspaceFlag F U r s) :
    ((upperLeEquiv U r s).symm y : SubspaceFlag F V r s).upper = y.upper.map U.subtype := rfl

private lemma finrank_comap_mkQ_eq [FiniteDimensional F V] (P : Submodule F V)
    (W : Submodule F (V ⧸ P)) {k : ℕ} (hP : Module.finrank F P ≤ k)
    (hW : Module.finrank F W = k - Module.finrank F P) :
    Module.finrank F ↥(W.comap P.mkQ) = k := by
  have h1 := finrank_map_mkQ_eq (le_comap_mkQ P W)
  rw [map_comap_eq_self ((range_mkQ P).symm ▸ le_top), hW] at h1
  have h2 := finrank_mono (le_comap_mkQ P W)
  omega

/-- Canonical equivalence between $(r, s)$-flags of a finite-dimensional space $V$ containing a
subspace $P \le V$ with $\dim_F P \le r \le s$ and $(r - \dim_F P, s - \dim_F P)$-flags of the
quotient $V / P$. -/
def lowerGeEquiv [FiniteDimensional F V] (P : Submodule F V) {r s : ℕ}
    (hP : Module.finrank F P ≤ r) (hrs : r ≤ s) :
    {x : SubspaceFlag F V r s // P ≤ x.lower} ≃
      SubspaceFlag F (V ⧸ P) (r - Module.finrank F P) (s - Module.finrank F P) where
  toFun x :=
    { lower := x.val.lower.map P.mkQ
      upper := x.val.upper.map P.mkQ
      finrank_lower := by rw [finrank_map_mkQ_eq x.property, x.val.finrank_lower]
      finrank_upper := by
          rw [finrank_map_mkQ_eq (x.property.trans x.val.lower_le_upper), x.val.finrank_upper]
      lower_le_upper := map_mono x.val.lower_le_upper }
  invFun y :=
    ⟨{ lower := y.lower.comap P.mkQ
       upper := y.upper.comap P.mkQ
       finrank_lower := by exact finrank_comap_mkQ_eq P y.lower hP y.finrank_lower
       finrank_upper := by exact finrank_comap_mkQ_eq P y.upper (hP.trans hrs) y.finrank_upper
       lower_le_upper := comap_mono y.lower_le_upper },
     le_comap_mkQ P y.lower⟩
  left_inv x := Subtype.ext <| SubspaceFlag.ext
    (by simpa [comap_map_mkQ P] using sup_eq_right.mpr x.property)
    (by simpa [comap_map_mkQ P] using sup_eq_right.mpr (x.property.trans x.val.lower_le_upper))
  right_inv y := SubspaceFlag.ext
    (map_comap_eq_self ((range_mkQ P).symm ▸ le_top))
    (map_comap_eq_self ((range_mkQ P).symm ▸ le_top))

/-- Definitional unfolding of `SubspaceFlag.lowerGeEquiv` on lower and upper subspaces. -/
theorem lowerGeEquiv_def [FiniteDimensional F V] (P : Submodule F V) {r s : ℕ}
    (hP : Module.finrank F P ≤ r) (hrs : r ≤ s)
    (x : {x : SubspaceFlag F V r s // P ≤ x.lower}) :
    (lowerGeEquiv P hP hrs x).lower = x.val.lower.map P.mkQ ∧
      (lowerGeEquiv P hP hrs x).upper = x.val.upper.map P.mkQ := ⟨rfl, rfl⟩

@[simp, grind =] theorem lowerGeEquiv_lower [FiniteDimensional F V] (P : Submodule F V) {r s : ℕ}
    (hP : Module.finrank F P ≤ r) (hrs : r ≤ s)
    (x : {x : SubspaceFlag F V r s // P ≤ x.lower}) :
    (lowerGeEquiv P hP hrs x).lower = x.val.lower.map P.mkQ := rfl

@[simp, grind =] theorem lowerGeEquiv_upper [FiniteDimensional F V] (P : Submodule F V) {r s : ℕ}
    (hP : Module.finrank F P ≤ r) (hrs : r ≤ s)
    (x : {x : SubspaceFlag F V r s // P ≤ x.lower}) :
    (lowerGeEquiv P hP hrs x).upper = x.val.upper.map P.mkQ := rfl

end Basic

section CountingAndBounds

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Over a finite division ring $F$ and finite-dimensional space $V$, the type of $(r, s)$-subspace
flags in $V$ is finite. -/
instance instFinite {r s : ℕ} : Finite (SubspaceFlag F V r s) := by
  have : Finite V := Module.finite_of_finite F
  exact Finite.of_equiv _ (toProdEquiv (F := F) (V := V) (r := r) (s := s)).symm

/-- Over a finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\,F$, the number of
$(r, s)$-flags in $V$ with prescribed $s$-dimensional upper subspace $B$ is $\binom{s}{r}_q$. -/
theorem natCard_upper_eq {B : Submodule F V} {r s : ℕ} (hB : Module.finrank F B = s) :
    Nat.card {x : SubspaceFlag F V r s // x.upper = B} = qBinom (Nat.card F) s r := by
  subst hB
  rw [← natCard_le_and_finrank_eq B r]
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨x.val.lower, x.val.lower_le_upper.trans_eq x.property, x.val.finrank_lower⟩
      invFun := fun A ↦ ⟨⟨A.val, B, A.property.2, rfl, A.property.1⟩, rfl⟩
      left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (SubspaceFlag.ext rfl hx.symm)
      right_inv := fun _ ↦ rfl }

/-- Over a finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\,F$, for $r \le s$ and an
$r$-dimensional subspace $A \le V$, the number of $(r, s)$-flags in $V$ with lower subspace $A$ is
$\binom{\dim_F V - r}{s - r}_q$. -/
theorem natCard_lower_eq {A : Submodule F V} {r s : ℕ} (hA : Module.finrank F A = r)
    (hrs : r ≤ s) :
    Nat.card {x : SubspaceFlag F V r s // x.lower = A} =
      qBinom (Nat.card F) (Module.finrank F V - r) (s - r) := by
  subst hA
  have htop := natCard_le_and_le_and_finrank_eq (le_top : A ≤ ⊤) (s - Module.finrank F A)
  rw [finrank_top] at htop
  rw [← htop]
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨x.val.upper, x.property.symm.trans_le x.val.lower_le_upper, le_top,
        by rw [x.val.finrank_upper, Nat.add_sub_of_le hrs]⟩
      invFun := fun B ↦ ⟨⟨A, B.val, rfl, by rw [B.property.2.2, Nat.add_sub_of_le hrs],
          B.property.1⟩, rfl⟩
      left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (SubspaceFlag.ext hx.symm rfl)
      right_inv := fun _ ↦ rfl }

/-- Over a finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\,F$, the total number of
$(r, s)$-subspace flags in $V$ is $\binom{\dim_F V}{s}_q \binom{s}{r}_q$. -/
theorem natCard_eq (r s : ℕ) :
    Nat.card (SubspaceFlag F V r s) =
      qBinom (Nat.card F) (Module.finrank F V) s * qBinom (Nat.card F) s r := by
  have : Finite V := Module.finite_of_finite F
  let f : SubspaceFlag F V r s → {B : Submodule F V // Module.finrank F B = s} :=
    fun x ↦ ⟨x.upper, x.finrank_upper⟩
  classical
  cases nonempty_fintype {B : Submodule F V // Module.finrank F B = s}
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  have hconst : ∀ B : {B : Submodule F V // Module.finrank F B = s},
      Nat.card {x : SubspaceFlag F V r s // f x = B} = qBinom (Nat.card F) s r := fun B ↦ by
    rw [← natCard_upper_eq (r := r) B.property]
    exact Nat.card_congr
      { toFun := fun x ↦ ⟨x.val, congr_arg Subtype.val x.property⟩
        invFun := fun x ↦ ⟨x.val, Subtype.ext x.property⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul,
    natCard_finrank_eq]

/-- Over a finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\,F$, the number of
$(r, s)$-flags of $V$ whose upper subspace lies in $U \le V$ is
$\binom{\dim_F U}{s}_q \binom{s}{r}_q$. -/
theorem natCard_upper_le (U : Submodule F V) (r s : ℕ) :
    Nat.card {x : SubspaceFlag F V r s // x.upper ≤ U} =
      qBinom (Nat.card F) (Module.finrank F U) s * qBinom (Nat.card F) s r := by
  rw [Nat.card_congr (upperLeEquiv U r s), natCard_eq]

/-- Over a finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\,F$, for a subspace
$P \le V$ with $\dim_F P \le r \le s$, the number of $(r, s)$-flags of $V$ containing $P$ is
$\binom{\dim_F V - \dim_F P}{s - \dim_F P}_q \binom{s - \dim_F P}{r - \dim_F P}_q$. -/
theorem natCard_le_lower (P : Submodule F V) {r s : ℕ}
    (hP : Module.finrank F P ≤ r) (hrs : r ≤ s) :
    Nat.card {x : SubspaceFlag F V r s // P ≤ x.lower} =
      qBinom (Nat.card F) (Module.finrank F V - Module.finrank F P) (s - Module.finrank F P) *
        qBinom (Nat.card F) (s - Module.finrank F P) (r - Module.finrank F P) := by
  have hquot : Module.finrank F (V ⧸ P) = Module.finrank F V - Module.finrank F P := by
    have h := P.finrank_quotient_add_finrank; omega
  rw [Nat.card_congr (lowerGeEquiv P hP hrs), natCard_eq, hquot]

/-- Uniform real lower bound on the cardinality of `SubspaceFlag F V r s` over a finite division
ring $F$ ($q = \mathrm{Nat.card}\,F \ge 2$): whenever $r \le s \le \dim_F V$,
$q^{s(\dim_F V - s) + r(s - r)} \le \mathrm{Nat.card}(\mathrm{SubspaceFlag}\,F\,V\,r\,s)$. -/
theorem natCast_pow_le_natCard {r s : ℕ} (hrs : r ≤ s) (hsV : s ≤ Module.finrank F V) :
    (Nat.card F : ℝ) ^ (s * (Module.finrank F V - s) + r * (s - r)) ≤
      (Nat.card (SubspaceFlag F V r s) : ℝ) := by
  have hq : 2 ≤ Nat.card F := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
  rw [natCard_eq, Nat.cast_mul, pow_add]
  exact mul_le_mul (natCast_pow_mul_sub_le_qBinom hq hsV) (natCast_pow_mul_sub_le_qBinom hq hrs)
    (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)

/-- Uniform real upper bound on the cardinality of `SubspaceFlag F V r s` over a finite division
ring $F$ ($q = \mathrm{Nat.card}\,F \ge 2$): whenever $r \le s \le \dim_F V$,
$\mathrm{Nat.card}(\mathrm{SubspaceFlag}\,F\,V\,r\,s) \le
C_q^2 \, q^{s(\dim_F V - s) + r(s - r)}$. -/
theorem natCast_natCard_le_qBinomConst_sq_mul_pow {r s : ℕ} (hrs : r ≤ s)
    (hsV : s ≤ Module.finrank F V) :
    (Nat.card (SubspaceFlag F V r s) : ℝ) ≤
      qBinomConst (Nat.card F : ℝ) ^ 2 *
        (Nat.card F : ℝ) ^ (s * (Module.finrank F V - s) + r * (s - r)) := by
  have hq : 2 ≤ Nat.card F := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
  have hq1 : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (by omega : 1 < Nat.card F)
  have hCpos : 0 < qBinomConst (Nat.card F : ℝ) := qBinomConst_pos hq1
  rw [natCard_eq, Nat.cast_mul]
  calc ((qBinom (Nat.card F) (Module.finrank F V) s : ℕ) : ℝ) *
        ((qBinom (Nat.card F) s r : ℕ) : ℝ)
      ≤ (qBinomConst (Nat.card F : ℝ) * (Nat.card F : ℝ) ^ (s * (Module.finrank F V - s))) *
          (qBinomConst (Nat.card F : ℝ) * (Nat.card F : ℝ) ^ (r * (s - r))) :=
        mul_le_mul (natCast_qBinom_le_qBinomConst_mul_pow hq hsV)
          (natCast_qBinom_le_qBinomConst_mul_pow hq hrs) (Nat.cast_nonneg _)
          (mul_nonneg hCpos.le (pow_nonneg (Nat.cast_nonneg _) _))
    _ = qBinomConst (Nat.card F : ℝ) ^ 2 *
          (Nat.card F : ℝ) ^ (s * (Module.finrank F V - s) + r * (s - r)) := by
        rw [pow_add]; ring

end CountingAndBounds

section ProjectiveDuality

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] {r s : ℕ}

/-- Dual $(r, s)$-subspace flag `(x.upper.dualAnnihilator, x.lower.dualAnnihilator)` in
`Module.Dual F V` associated to `x : SubspaceFlag F V r s` when $\dim_F V = r + s$. -/
def dual (hV : Module.finrank F V = r + s) (x : SubspaceFlag F V r s) :
    SubspaceFlag F (Module.Dual F V) r s where
  lower := x.upper.dualAnnihilator
  upper := x.lower.dualAnnihilator
  finrank_lower := by
    have h := _root_.Subspace.finrank_add_finrank_dualAnnihilator_eq x.upper
    have hx := x.finrank_upper; omega
  finrank_upper := by
    have h := _root_.Subspace.finrank_add_finrank_dualAnnihilator_eq x.lower
    have hx := x.finrank_lower; omega
  lower_le_upper := _root_.Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr x.lower_le_upper

/-- Definitional unfolding of `SubspaceFlag.dual` on lower and upper subspaces. -/
theorem dual_def (hV : Module.finrank F V = r + s) (x : SubspaceFlag F V r s) :
    (x.dual hV).lower = x.upper.dualAnnihilator ∧
      (x.dual hV).upper = x.lower.dualAnnihilator := ⟨rfl, rfl⟩

@[simp, grind =] theorem dual_lower (hV : Module.finrank F V = r + s) (x : SubspaceFlag F V r s) :
    (x.dual hV).lower = x.upper.dualAnnihilator := rfl

@[simp, grind =] theorem dual_upper (hV : Module.finrank F V = r + s) (x : SubspaceFlag F V r s) :
    (x.dual hV).upper = x.lower.dualAnnihilator := rfl

/-- Primal $(r, s)$-subspace flag `(y.upper.dualCoannihilator, y.lower.dualCoannihilator)` in $V$
recovered from `y : SubspaceFlag F (Module.Dual F V) r s` when $\dim_F V = r + s$. -/
def codual (hV : Module.finrank F V = r + s) (y : SubspaceFlag F (Module.Dual F V) r s) :
    SubspaceFlag F V r s where
  lower := y.upper.dualCoannihilator
  upper := y.lower.dualCoannihilator
  finrank_lower := by
    have h := _root_.Subspace.finrank_add_finrank_dualCoannihilator_eq y.upper
    have hy := y.finrank_upper; omega
  finrank_upper := by
    have h := _root_.Subspace.finrank_add_finrank_dualCoannihilator_eq y.lower
    have hy := y.finrank_lower; omega
  lower_le_upper := by
    rw [← _root_.Subspace.dualAnnihilator_le_dualAnnihilator_iff,
      _root_.Subspace.dualCoannihilator_dualAnnihilator_eq,
      _root_.Subspace.dualCoannihilator_dualAnnihilator_eq]
    exact y.lower_le_upper

/-- Definitional unfolding of `SubspaceFlag.codual` on lower and upper subspaces. -/
theorem codual_def (hV : Module.finrank F V = r + s)
    (y : SubspaceFlag F (Module.Dual F V) r s) :
    (y.codual hV).lower = y.upper.dualCoannihilator ∧
      (y.codual hV).upper = y.lower.dualCoannihilator := ⟨rfl, rfl⟩

@[simp, grind =] theorem codual_lower (hV : Module.finrank F V = r + s)
    (y : SubspaceFlag F (Module.Dual F V) r s) :
    (y.codual hV).lower = y.upper.dualCoannihilator := rfl

@[simp, grind =] theorem codual_upper (hV : Module.finrank F V = r + s)
    (y : SubspaceFlag F (Module.Dual F V) r s) :
    (y.codual hV).upper = y.lower.dualCoannihilator := rfl

@[simp, grind =] theorem codual_dual (hV : Module.finrank F V = r + s) (x : SubspaceFlag F V r s) :
    (x.dual hV).codual hV = x := by
  ext1 <;> exact _root_.Subspace.dualAnnihilator_dualCoannihilator_eq

@[simp, grind =] theorem dual_codual (hV : Module.finrank F V = r + s)
    (y : SubspaceFlag F (Module.Dual F V) r s) : (y.codual hV).dual hV = y := by
  ext1 <;> exact _root_.Subspace.dualCoannihilator_dualAnnihilator_eq

/-- Projective duality bijection `SubspaceFlag F V r s ≃ SubspaceFlag F (Module.Dual F V) r s`
when $\dim_F V = r + s$. -/
def dualEquiv (hV : Module.finrank F V = r + s) :
    SubspaceFlag F V r s ≃ SubspaceFlag F (Module.Dual F V) r s where
  toFun := dual hV
  invFun := codual hV
  left_inv := codual_dual hV
  right_inv := dual_codual hV

/-- Definitional unfolding of the forward map of `SubspaceFlag.dualEquiv`. -/
theorem dualEquiv_def (hV : Module.finrank F V = r + s) :
    (dualEquiv hV : SubspaceFlag F V r s → SubspaceFlag F (Module.Dual F V) r s) = dual hV := rfl

@[simp, grind =] theorem dualEquiv_apply (hV : Module.finrank F V = r + s)
    (x : SubspaceFlag F V r s) : dualEquiv hV x = x.dual hV := rfl

@[simp, grind =] theorem dualEquiv_symm_apply (hV : Module.finrank F V = r + s)
    (y : SubspaceFlag F (Module.Dual F V) r s) : (dualEquiv hV).symm y = y.codual hV := rfl

/-- When $\dim_F V = r + s$, the lower subspace of `x.dual hV` is disjoint from the upper subspace
of `y.dual hV` if and only if `y.lower` is disjoint from `x.upper`. -/
theorem disjoint_dualAnnihilator_iff (hV : Module.finrank F V = r + s)
    (x y : SubspaceFlag F V r s) :
    Disjoint (x.dual hV).lower (y.dual hV).upper ↔ Disjoint y.lower x.upper := by
  rw [dual_lower, dual_upper, disjoint_dualAnnihilator_iff_disjoint_of_finrank_add_eq
    (by rw [x.finrank_upper, y.finrank_lower, hV, add_comm]), disjoint_comm]

end ProjectiveDuality

end SubspaceFlag

end Submodule

/-! ### 4. Subspace Flag Kneser Graphs and Projective Duality Isomorphism -/

namespace SimpleGraph

section SubspaceFlagKneser

/-- The **subspace flag Kneser graph** on `Submodule.SubspaceFlag F V r s`: two distinct
$(r, s)$-flags $(A_1, B_1)$ and $(A_2, B_2)$ are adjacent (opposite) if and only if
$A_1 \sqcap B_2 = \bot$ and $A_2 \sqcap B_1 = \bot$ (`x ≠ y` ensures looplessness at $r = 0$). -/
def subspaceFlagKneserGraph (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V]
    (r s : ℕ) : SimpleGraph (Submodule.SubspaceFlag F V r s) where
  Adj x y := x ≠ y ∧ Disjoint x.lower y.upper ∧ Disjoint y.lower x.upper
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `SimpleGraph.subspaceFlagKneserGraph` adjacency. -/
theorem subspaceFlagKneserGraph_def (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V]
    (r s : ℕ) : (subspaceFlagKneserGraph F V r s).Adj =
      fun x y ↦ x ≠ y ∧ Disjoint x.lower y.upper ∧ Disjoint y.lower x.upper := rfl

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- Adjacency relation of `SimpleGraph.subspaceFlagKneserGraph`. -/
theorem subspaceFlagKneserGraph_adj {r s : ℕ} (x y : Submodule.SubspaceFlag F V r s) :
    (subspaceFlagKneserGraph F V r s).Adj x y ↔
      x ≠ y ∧ Disjoint x.lower y.upper ∧ Disjoint y.lower x.upper := Iff.rfl

@[simp, grind =] theorem subspaceFlagKneserGraph_adj_iff {r s : ℕ}
    {x y : Submodule.SubspaceFlag F V r s} :
    (subspaceFlagKneserGraph F V r s).Adj x y ↔
      x ≠ y ∧ Disjoint x.lower y.upper ∧ Disjoint y.lower x.upper := Iff.rfl

/-- Whenever $1 \le r$, adjacency in `subspaceFlagKneserGraph F V r s` reduces to mutual
disjointness `Disjoint x.lower y.upper ∧ Disjoint y.lower x.upper` (since $x = y$ is ruled out by
$\dim_F x.\mathrm{lower} = r \ge 1$). -/
theorem subspaceFlagKneserGraph_adj_iff_disjoint {r s : ℕ} (hr : 1 ≤ r)
    {x y : Submodule.SubspaceFlag F V r s} :
    (subspaceFlagKneserGraph F V r s).Adj x y ↔
      Disjoint x.lower y.upper ∧ Disjoint y.lower x.upper := by
  rw [subspaceFlagKneserGraph_adj_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  have hbot : x.lower = ⊥ := le_bot_iff.mp fun v hv ↦ h.1.le_bot ⟨hv, x.lower_le_upper hv⟩
  have hdim := x.finrank_lower; rw [hbot, finrank_bot] at hdim; omega

/-- A set $S$ of $(r, s)$-flags is an independent set (coclique) in `subspaceFlagKneserGraph` if
and only if no two distinct flags in $S$ are opposite. -/
theorem isIndepSet_subspaceFlagKneserGraph_iff {r s : ℕ}
    {S : Set (Submodule.SubspaceFlag F V r s)} :
    (subspaceFlagKneserGraph F V r s).IsIndepSet S ↔
      ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x ≠ y →
        ¬ (Disjoint x.lower y.upper ∧ Disjoint y.lower x.upper) := by
  rw [SimpleGraph.isIndepSet_iff]
  exact ⟨fun h x hx y hy hne hdisj ↦ h hx hy hne ⟨hne, hdisj⟩,
    fun h x hx y hy hne hadj ↦ h hx hy hne hadj.2⟩

/-- When $1 \le r$, a set $S$ of $(r, s)$-flags is an independent set (coclique) in
`subspaceFlagKneserGraph F V r s` if and only if for all $x, y \in S$ (not necessarily distinct),
`¬ (Disjoint x.lower y.upper ∧ Disjoint y.lower x.upper)`. -/
theorem isIndepSet_subspaceFlagKneserGraph_iff_forall {r s : ℕ} (hr : 1 ≤ r)
    {S : Set (Submodule.SubspaceFlag F V r s)} :
    (subspaceFlagKneserGraph F V r s).IsIndepSet S ↔
      ∀ x ∈ S, ∀ y ∈ S, ¬ (Disjoint x.lower y.upper ∧ Disjoint y.lower x.upper) := by
  rw [isIndepSet_subspaceFlagKneserGraph_iff]
  refine ⟨fun h x hx y hy hdisj ↦ ?_, fun h x hx y hy _ ↦ h x hx y hy⟩
  rcases eq_or_ne x y with rfl | hne
  · exact absurd ((subspaceFlagKneserGraph_adj_iff_disjoint hr).mpr hdisj)
      ((subspaceFlagKneserGraph F V r s).loopless.irrefl x)
  · exact h hx hy hne hdisj

end SubspaceFlagKneser

section DualityIso

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **Projective duality isomorphism** for subspace flag Kneser graphs: whenever
$\dim_F V = r + s$, `Submodule.SubspaceFlag.dualEquiv hV` defines a canonical graph isomorphism
between `subspaceFlagKneserGraph F V r s` and `subspaceFlagKneserGraph F (Module.Dual F V) r s`. -/
def subspaceFlagKneserGraphIsoDual {r s : ℕ} (hV : Module.finrank F V = r + s) :
    subspaceFlagKneserGraph F V r s ≃g subspaceFlagKneserGraph F (Module.Dual F V) r s where
  toEquiv := Submodule.SubspaceFlag.dualEquiv hV
  map_rel_iff' := by
    intro x y
    change (subspaceFlagKneserGraph F (Module.Dual F V) r s).Adj
        (Submodule.SubspaceFlag.dualEquiv hV x) (Submodule.SubspaceFlag.dualEquiv hV y) ↔
      (subspaceFlagKneserGraph F V r s).Adj x y
    rw [subspaceFlagKneserGraph_adj_iff, subspaceFlagKneserGraph_adj_iff,
      (Submodule.SubspaceFlag.dualEquiv hV).injective.ne_iff,
      Submodule.SubspaceFlag.dualEquiv_apply, Submodule.SubspaceFlag.dualEquiv_apply,
      Submodule.SubspaceFlag.disjoint_dualAnnihilator_iff hV x y,
      Submodule.SubspaceFlag.disjoint_dualAnnihilator_iff hV y x]
    exact and_congr_right' and_comm

/-- Definitional unfolding of the underlying equivalence of `subspaceFlagKneserGraphIsoDual`. -/
theorem subspaceFlagKneserGraphIsoDual_def {r s : ℕ} (hV : Module.finrank F V = r + s) :
    (subspaceFlagKneserGraphIsoDual hV).toEquiv = Submodule.SubspaceFlag.dualEquiv hV := rfl

@[simp, grind =] theorem subspaceFlagKneserGraphIsoDual_toEquiv {r s : ℕ}
    (hV : Module.finrank F V = r + s) :
    (subspaceFlagKneserGraphIsoDual hV).toEquiv = Submodule.SubspaceFlag.dualEquiv hV := rfl

@[simp, grind =] theorem subspaceFlagKneserGraphIsoDual_apply {r s : ℕ}
    (hV : Module.finrank F V = r + s) (x : Submodule.SubspaceFlag F V r s) :
    subspaceFlagKneserGraphIsoDual hV x = x.dual hV := rfl

@[simp, grind =] theorem subspaceFlagKneserGraphIsoDual_symm_apply {r s : ℕ}
    (hV : Module.finrank F V = r + s) (y : Submodule.SubspaceFlag F (Module.Dual F V) r s) :
    (subspaceFlagKneserGraphIsoDual hV).symm y = y.codual hV := rfl

/-- Projective duality preserves cocliques (independent sets) of `subspaceFlagKneserGraph`. -/
theorem isIndepSet_image_dual_iff {r s : ℕ} (hV : Module.finrank F V = r + s)
    {S : Set (Submodule.SubspaceFlag F V r s)} :
    (subspaceFlagKneserGraph F (Module.Dual F V) r s).IsIndepSet
        (Submodule.SubspaceFlag.dual hV '' S) ↔
      (subspaceFlagKneserGraph F V r s).IsIndepSet S := by
  rw [SimpleGraph.isIndepSet_iff, SimpleGraph.isIndepSet_iff]
  refine ⟨fun h x hx y hy hne hadj ↦ ?_, fun h u hu w hw hne hadj ↦ ?_⟩
  · exact h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      ((Submodule.SubspaceFlag.dualEquiv hV).injective.ne hne)
      ((subspaceFlagKneserGraphIsoDual hV).map_adj_iff.mpr hadj)
  · obtain ⟨x, hx, rfl⟩ := hu; obtain ⟨y, hy, rfl⟩ := hw
    exact h hx hy (fun hxy ↦ hne (congr_arg _ hxy))
      ((subspaceFlagKneserGraphIsoDual hV).map_adj_iff.mp hadj)

/-- Projective duality preserves maximal cocliques (maximal independent sets) of
`subspaceFlagKneserGraph`. -/
theorem maximal_isIndepSet_image_dual_iff {r s : ℕ} (hV : Module.finrank F V = r + s)
    {S : Set (Submodule.SubspaceFlag F V r s)} :
    Maximal (subspaceFlagKneserGraph F (Module.Dual F V) r s).IsIndepSet
        (Submodule.SubspaceFlag.dual hV '' S) ↔
      Maximal (subspaceFlagKneserGraph F V r s).IsIndepSet S := by
  let e := Submodule.SubspaceFlag.dualEquiv hV
  rw [Maximal, Maximal, isIndepSet_image_dual_iff hV]
  refine and_congr_right fun _ ↦ ⟨fun hmax T hT hST x hxT ↦ ?_, fun hmax T hT hST y hyT ↦ ?_⟩
  · obtain ⟨y, hyS, hyx⟩ := hmax (y := e '' T) ((isIndepSet_image_dual_iff hV).mpr hT)
      (Set.image_mono hST) ⟨x, hxT, rfl⟩
    exact (e.injective hyx) ▸ hyS
  · have hT' : (subspaceFlagKneserGraph F V r s).IsIndepSet (e.symm '' T) := by
      have heq : Submodule.SubspaceFlag.dual hV '' (e.symm '' T) = T :=
        Set.image_image (Submodule.SubspaceFlag.dual hV) e.symm T ▸ by simp [e]
      exact (isIndepSet_image_dual_iff hV).mp (heq.symm ▸ hT)
    have hST' : S ⊆ e.symm '' T := fun x hxS ↦ ⟨e x, hST ⟨x, hxS, rfl⟩, e.symm_apply_apply x⟩
    exact ⟨e.symm y, hmax hT' hST' ⟨y, hyT, rfl⟩, by simp [e]⟩

end DualityIso

section RationalWitnesses

private lemma stdBasisVec_ne_zero (i : Fin 3) : (Pi.single i (1 : ℚ) : Fin 3 → ℚ) ≠ 0 := by
  intro h; have hi := congr_fun h i; simp at hi

private lemma notMem_span_single_of_ne {i j : Fin 3} (hij : i ≠ j) :
    (Pi.single i (1 : ℚ) : Fin 3 → ℚ) ∉ Submodule.span ℚ {Pi.single j (1 : ℚ)} := by
  intro hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hi := congr_fun hc i
  simp [Pi.single_eq_of_ne hij] at hi

private def coordFlag (i j : Fin 3) (hij : i ≠ j) :
    Submodule.SubspaceFlag ℚ (Fin 3 → ℚ) 1 2 where
  lower := ℚ ∙ (Pi.single i (1 : ℚ) : Fin 3 → ℚ)
  upper := (ℚ ∙ (Pi.single i (1 : ℚ) : Fin 3 → ℚ)) ⊔ (ℚ ∙ (Pi.single j (1 : ℚ) : Fin 3 → ℚ))
  finrank_lower := finrank_span_singleton (stdBasisVec_ne_zero i)
  finrank_upper := by
    rw [Submodule.finrank_sup_span_singleton (notMem_span_single_of_ne hij.symm),
      finrank_span_singleton (stdBasisVec_ne_zero i)]
  lower_le_upper := le_sup_left

private lemma disjoint_span_single_sup {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) :
    Disjoint (ℚ ∙ (Pi.single i (1 : ℚ) : Fin 3 → ℚ))
      ((ℚ ∙ (Pi.single j (1 : ℚ) : Fin 3 → ℚ)) ⊔ (ℚ ∙ (Pi.single k (1 : ℚ) : Fin 3 → ℚ))) := by
  rw [disjoint_iff, Submodule.eq_bot_iff]
  rintro x ⟨hxi, hxjk⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxi
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hxjk
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have ha : a = 0 := by
    simpa [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik] using congr_fun huw.symm i
  simp [ha]

/-- Positive adjacency witness in `subspaceFlagKneserGraph ℚ (Fin 3 → ℚ) 1 2`: the coordinate
flags $(\mathbb{Q} e_0, \mathbb{Q} e_0 \oplus \mathbb{Q} e_1)$ and
$(\mathbb{Q} e_2, \mathbb{Q} e_1 \oplus \mathbb{Q} e_2)$ are opposite. -/
theorem exists_adj_subspaceFlagKneserGraph_fin_three_rat :
    ∃ x y : Submodule.SubspaceFlag ℚ (Fin 3 → ℚ) 1 2,
      (subspaceFlagKneserGraph ℚ (Fin 3 → ℚ) 1 2).Adj x y := by
  refine ⟨coordFlag 0 1 (by decide), coordFlag 2 1 (by decide), ?_⟩
  rw [subspaceFlagKneserGraph_adj_iff_disjoint le_rfl]
  exact ⟨disjoint_span_single_sup (by decide) (by decide),
    disjoint_span_single_sup (by decide) (by decide)⟩

/-- Negative adjacency witness in `subspaceFlagKneserGraph ℚ (Fin 3 → ℚ) 1 2`: the distinct
coordinate flags $(\mathbb{Q} e_0, \mathbb{Q} e_0 \oplus \mathbb{Q} e_1)$ and
$(\mathbb{Q} e_1, \mathbb{Q} e_0 \oplus \mathbb{Q} e_1)$ sharing an upper plane are not
adjacent. -/
theorem exists_ne_and_not_adj_subspaceFlagKneserGraph_fin_three_rat :
    ∃ x y : Submodule.SubspaceFlag ℚ (Fin 3 → ℚ) 1 2,
      x ≠ y ∧ ¬ (subspaceFlagKneserGraph ℚ (Fin 3 → ℚ) 1 2).Adj x y := by
  refine ⟨coordFlag 0 1 (by decide), coordFlag 1 0 (by decide), ?_, ?_⟩
  · intro heq
    have hlow := congr_arg Submodule.SubspaceFlag.lower heq
    have hmem : (Pi.single 0 (1 : ℚ) : Fin 3 → ℚ) ∈ (coordFlag 1 0 (by decide)).lower := by
      rw [← hlow]; exact Submodule.mem_span_singleton_self _
    exact notMem_span_single_of_ne (i := 0) (j := 1) (by decide) hmem
  · rw [subspaceFlagKneserGraph_adj_iff]
    rintro ⟨-, hdisj, -⟩
    have hmem : (Pi.single 0 (1 : ℚ) : Fin 3 → ℚ) ∈
        (coordFlag 0 1 (by decide)).lower ⊓ (coordFlag 1 0 (by decide)).upper :=
      ⟨Submodule.mem_span_singleton_self _, Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self _)⟩
    exact stdBasisVec_ne_zero 0 (hdisj.le_bot hmem)

end RationalWitnesses

end SimpleGraph

end
