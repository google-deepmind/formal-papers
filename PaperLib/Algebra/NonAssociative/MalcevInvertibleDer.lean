module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Trace
public import PaperLib.Algebra.NonAssoc.Malcev.Basic
public import PaperLib.Algebra.NonAssociative.BracketLeibnizDerivation
public import PaperLib.Algebra.NonAssociative.MalcevLieAlg

import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import PaperLib.Algebra.NonAssociative.LeibnizJordanChevalley

/-!
# Solvability and Ordinary Derivations of Malcev Algebras

This module establishes two core ingredients for the Malcev algebra case of the
Kaygorodov–Popov theorem (2016):

1. **Solvability of $\mathcal{L}(M)$ implies nilpotency of $M$**: if a finite-dimensional Malcev
   algebra $M$ over an algebraically closed field $K$ of characteristic zero has solvable
   multiplication Lie algebra `mulLieAlg K M` and admits an invertible diagonalizable left Leibniz
   derivation $S$ of order $n \ge 2$, then every left multiplication `mulL K M x` on an
   $S$-eigenvector is nilpotent, so Lie's theorem forces all weights on `mulL K M x` to vanish and
   `MalcevBracketRing M` is nilpotent.
2. **Ordinary-derivation case ($n = 2$) via Cartan's criterion**: if $M$ admits an invertible
   diagonalizable derivation $S$, then the trace form of `mulLieAlg K M` on $M$ vanishes
   identically, so Cartan's criterion for solvability implies that `mulLieAlg K M` is solvable.

## Main declarations

* `PaperLib.MalcevAlgebra.isNilpotent_mulL_of_mem_eigenspace`
* `PaperLib.MalcevAlgebra.trace_mulL_eq_zero_of_isUnit_leftLeibnizDer`
* `PaperLib.MalcevAlgebra.isNilpotent_of_isSolvable_mulLieAlg`
* `PaperLib.MalcevAlgebra.isSolvable_mulLieAlg_of_isUnit_der`

## References

* I. Kaygorodov and Yu. Popov, *A characterization of nilpotent nonassociative algebras by
  invertible Leibniz-derivations*, J. Algebra 456 (2016), 323–347.
* A. A. Sagle, *Malcev algebras*, Trans. Amer. Math. Soc. 101 (1961), 426–458.
* E. N. Kuz'min, *Mal'tsev algebras and their representations*, Algebra and Logic 7 (1968),
  233–244.
* Zeyu Hao, Liangyun Chen, *Local derivations is a Lie algebra*, arXiv:2609.09198 (2026) (source
  licensed under CC0 1.0).
-/

public section

namespace PaperLib.MalcevAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Solvability of $\mathcal{L}(M)$ implies nilpotency of $M$ -/

section SolvableImpliesNilpotent

private theorem mulRight_eq_neg_mulLeft {K M : Type*} [Field K] [MalcevRing M] [MalcevAlgebra K M]
    (x : MalcevBracketRing M) :
    LinearMap.mulRight K x = -LinearMap.mulLeft K x := by
  ext y
  change MalcevBracketRing.of ⁅MalcevBracketRing.toMalcev y, MalcevBracketRing.toMalcev x⁆ =
    -MalcevBracketRing.of ⁅MalcevBracketRing.toMalcev x, MalcevBracketRing.toMalcev y⁆
  rw [MalcevRing.lie_skew (MalcevBracketRing.toMalcev y) (MalcevBracketRing.toMalcev x)]
  rfl

/-- If `S` is an invertible diagonalizable left Leibniz derivation of order `n ≥ 2` on
`MalcevBracketRing M` in characteristic zero, then `mulL K M x` is nilpotent for every
`S`-eigenvector `x`. -/
theorem isNilpotent_mulL_of_mem_eigenspace {K M : Type*} [Field K] [CharZero K]
    [MalcevRing M] [MalcevAlgebra K M] [FiniteDimensional K M]
    {n : ℕ} (hn : 2 ≤ n) {S : Module.End K (MalcevBracketRing M)}
    (hSf : NonAssocRing.IsFLeibnizDer K (MalcevBracketRing M)
      (NonAssocRing.leftArrangement (by omega : 1 ≤ n)) S)
    (hSu : IsUnit S) (hSspan : ⨆ μ : K, S.eigenspace μ = ⊤)
    {μ : K} {x : M} (hx : MalcevBracketRing.of x ∈ S.eigenspace μ) :
    IsNilpotent (mulL K M x) := by
  let : FiniteDimensional K (MalcevBracketRing M) := ‹FiniteDimensional K M›
  have hnilR : IsNilpotent (LinearMap.mulRight K (MalcevBracketRing.of x)) :=
    PaperLib.NonAssocRing.isNilpotent_mulRight_of_mem_eigenspace_leftLeibnizDer
      hn hSf hSu hSspan hx
  rw [mulRight_eq_neg_mulLeft] at hnilR
  have hnilL : IsNilpotent (LinearMap.mulLeft K (MalcevBracketRing.of x)) := by
    obtain ⟨k, hk⟩ := hnilR
    refine ⟨k, ?_⟩
    have hneg : (-LinearMap.mulLeft K (MalcevBracketRing.of x)) ^ k =
        (-1 : K) ^ k • (LinearMap.mulLeft K (MalcevBracketRing.of x)) ^ k := by
      rw [show -LinearMap.mulLeft K (MalcevBracketRing.of x) =
        (-1 : K) • LinearMap.mulLeft K (MalcevBracketRing.of x) by simp, smul_pow]
    rw [hneg] at hk
    exact (smul_eq_zero.mp hk).resolve_left (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero))
  obtain ⟨k, hk⟩ := hnilL
  refine ⟨k, ?_⟩
  ext y
  have hpow : ∀ (j : ℕ) (z : M),
      MalcevBracketRing.of (((mulL K M x) ^ j) z) =
        ((LinearMap.mulLeft K (MalcevBracketRing.of x)) ^ j) (MalcevBracketRing.of z) := by
    intro j z
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih, mulL_apply]
      rfl
  change MalcevBracketRing.toMalcev (MalcevBracketRing.of (((mulL K M x) ^ k) y)) = 0
  rw [hpow k y, hk, LinearMap.zero_apply]
  rfl

/-- Every left multiplication operator `mulL K M x` has trace zero when `MalcevBracketRing M`
admits an invertible diagonalizable left Leibniz derivation in characteristic zero. -/
theorem trace_mulL_eq_zero_of_isUnit_leftLeibnizDer {K M : Type*} [Field K] [CharZero K]
    [MalcevRing M] [MalcevAlgebra K M] [FiniteDimensional K M]
    {n : ℕ} (hn : 2 ≤ n) {S : Module.End K (MalcevBracketRing M)}
    (hSf : NonAssocRing.IsFLeibnizDer K (MalcevBracketRing M)
      (NonAssocRing.leftArrangement (by omega : 1 ≤ n)) S)
    (hSu : IsUnit S) (hSspan : ⨆ μ : K, S.eigenspace μ = ⊤) (x : M) :
    LinearMap.trace K M (mulL K M x) = 0 := by
  let τ : MalcevBracketRing M →ₗ[K] K :=
    (LinearMap.trace K M).comp (mulL K M)
  have hker : LinearMap.ker τ = ⊤ := by
    rw [eq_top_iff, ← hSspan]
    refine iSup_le fun μ v hv ↦ ?_
    rw [LinearMap.mem_ker]
    have hnil := isNilpotent_mulL_of_mem_eigenspace hn hSf hSu hSspan
      (x := MalcevBracketRing.toMalcev v) hv
    exact (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  have hx : MalcevBracketRing.of x ∈ LinearMap.ker τ := hker ▸ Submodule.mem_top
  exact LinearMap.mem_ker.mp hx

/-- If `mulLieAlg K M` is solvable over an algebraically closed field of characteristic zero and
`MalcevBracketRing M` admits an invertible diagonalizable left Leibniz derivation, then
`MalcevBracketRing M` is nilpotent. -/
theorem isNilpotent_of_isSolvable_mulLieAlg {K M : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [MalcevRing M] [MalcevAlgebra K M] [FiniteDimensional K M]
    {n : ℕ} (hn : 2 ≤ n) {S : Module.End K (MalcevBracketRing M)}
    (hSf : NonAssocRing.IsFLeibnizDer K (MalcevBracketRing M)
      (NonAssocRing.leftArrangement (by omega : 1 ≤ n)) S)
    (hSu : IsUnit S) (hSspan : ⨆ μ : K, S.eigenspace μ = ⊤)
    (hsolv : LieAlgebra.IsSolvable (mulLieAlg K M)) :
    NonAssocAlgebra.IsNilpotent K (MalcevBracketRing M) := by
  let 𝔤 := mulLieAlg K M
  have hstep : ∀ (r : ℕ) (N : LieSubmodule K 𝔤 M),
      Module.finrank K M - Module.finrank K N ≤ r →
      ∀ (f : Fin r → M) (v : M),
        ((List.ofFn (fun i ↦ mulL K M (f i))).prod) v ∈ N := by
    intro r
    induction r with
    | zero =>
      intro N hN f v
      have htop : N = ⊤ := by
        have hle : Module.finrank K M ≤ Module.finrank K N := Nat.sub_eq_zero_iff_le.mp (by omega)
        have hsub : N.toSubmodule = ⊤ :=
          Submodule.eq_top_of_finrank_eq
            (le_antisymm (Submodule.finrank_le N.toSubmodule) hle)
        exact eq_top_iff.mpr fun x _ ↦ by
          change x ∈ N.toSubmodule; rw [hsub]; exact Submodule.mem_top
      rw [htop]
      exact LieSubmodule.mem_top _
    | succ r ih =>
      intro N hN f v
      by_cases htop : N = ⊤
      · rw [htop]; exact LieSubmodule.mem_top _
      · have hnt : Nontrivial (M ⧸ N) := by
          obtain ⟨x, hx⟩ : ∃ x : M, x ∉ N := by
            by_contra hall; push Not at hall; exact htop (eq_top_iff.mpr fun x _ ↦ hall x)
          refine ⟨⟨LieSubmodule.Quotient.mk' N x, 0, fun h0 ↦ hx ?_⟩⟩
          exact (LieSubmodule.Quotient.mk_eq_zero N).mp h0
        obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable K 𝔤 (M ⧸ N)
        obtain ⟨wbar, hwbar_ne⟩ := exists_ne (0 : LieModule.weightSpace (M ⧸ N) χ)
        have hwbar0 : (wbar : M ⧸ N) ≠ 0 := fun h ↦ hwbar_ne (Subtype.ext h)
        have hwbar_lie : ∀ T : 𝔤, ⁅T, (wbar : M ⧸ N)⁆ = χ T • (wbar : M ⧸ N) := fun T ↦ by
          have hmem := wbar.property; rw [LieModule.mem_weightSpace] at hmem; exact hmem T
        have hχ_mulL : ∀ x : M, χ ⟨mulL K M x, mulL_mem_mulLieAlg K M x⟩ = 0 := by
          let φ : MalcevBracketRing M →ₗ[K] K :=
            { toFun := fun z ↦ χ ⟨mulL K M (MalcevBracketRing.toMalcev z),
                mulL_mem_mulLieAlg K M (MalcevBracketRing.toMalcev z)⟩
              map_add' := fun z₁ z₂ ↦ by
                have heq : (⟨mulL K M (MalcevBracketRing.toMalcev (z₁ + z₂)),
                    mulL_mem_mulLieAlg K M _⟩ : 𝔤) =
                    ⟨mulL K M (MalcevBracketRing.toMalcev z₁), mulL_mem_mulLieAlg K M _⟩ +
                    ⟨mulL K M (MalcevBracketRing.toMalcev z₂), mulL_mem_mulLieAlg K M _⟩ := by
                  ext; simp [map_add]
                rw [heq, map_add]
              map_smul' := fun c z ↦ by
                have heq : (⟨mulL K M (MalcevBracketRing.toMalcev (c • z)),
                    mulL_mem_mulLieAlg K M _⟩ : 𝔤) =
                    c • ⟨mulL K M (MalcevBracketRing.toMalcev z), mulL_mem_mulLieAlg K M _⟩ := by
                  ext; simp [map_smul]
                rw [heq, map_smul, RingHom.id_apply] }
          have hker : LinearMap.ker φ = ⊤ := by
            rw [eq_top_iff, ← hSspan]
            refine iSup_le fun μ z hz ↦ ?_
            rw [LinearMap.mem_ker]
            let x := MalcevBracketRing.toMalcev z
            let Tx : 𝔤 := ⟨mulL K M x, mulL_mem_mulLieAlg K M x⟩
            have hnil := isNilpotent_mulL_of_mem_eigenspace hn hSf hSu hSspan (x := x) hz
            obtain ⟨k, hk⟩ := hnil
            have hpow : ∀ j : ℕ,
                ((LieModule.toEnd K 𝔤 (M ⧸ N) Tx) ^ j) (wbar : M ⧸ N) =
                (χ Tx) ^ j • (wbar : M ⧸ N) := by
              intro j
              induction j with
              | zero => simp
              | succ j ihj =>
                rw [pow_succ', mul_apply_eq_comp, ihj, map_smul]
                change (χ Tx) ^ j • ⁅Tx, (wbar : M ⧸ N)⁆ = _
                rw [hwbar_lie Tx, smul_smul, pow_succ]
            have hkill : ((LieModule.toEnd K 𝔤 (M ⧸ N) Tx) ^ k) (wbar : M ⧸ N) = 0 := by
              obtain ⟨w, hw⟩ := N.toSubmodule.mkQ_surjective (wbar : M ⧸ N)
              have hq : ∀ j : ℕ,
                  ((LieModule.toEnd K 𝔤 (M ⧸ N) Tx) ^ j) (LieSubmodule.Quotient.mk' N w) =
                  LieSubmodule.Quotient.mk' N (((mulL K M x) ^ j) w) := by
                intro j
                induction j with
                | zero => simp
                | succ j ihj =>
                  rw [pow_succ', mul_apply_eq_comp, ihj, pow_succ', mul_apply_eq_comp]
                  rfl
              have hw' : LieSubmodule.Quotient.mk' N w = (wbar : M ⧸ N) := hw
              rw [← hw', hq k, hk, LinearMap.zero_apply, map_zero]
            rw [hpow k] at hkill
            exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hkill).resolve_right hwbar0)
          intro x
          exact LinearMap.mem_ker.mp (hker ▸ Submodule.mem_top : MalcevBracketRing.of x ∈ _)
        let qN : M →ₗ[K] (M ⧸ N) := (LieSubmodule.Quotient.mk' N).toLinearMap
        let N' : LieSubmodule K 𝔤 M :=
          { toSubmodule := (K ∙ (wbar : M ⧸ N)).comap qN
            lie_mem := by
              intro T u hu
              change u ∈ (K ∙ (wbar : M ⧸ N)).comap qN at hu
              change ⁅T, u⁆ ∈ (K ∙ (wbar : M ⧸ N)).comap qN
              rw [Submodule.mem_comap, Submodule.mem_span_singleton] at hu ⊢
              obtain ⟨c, hc⟩ := hu
              refine ⟨c * χ T, ?_⟩
              have hlie : qN ⁅T, u⁆ = ⁅T, qN u⁆ :=
                (LieSubmodule.Quotient.mk' N).map_lie T u
              rw [hlie, ← hc, lie_smul, hwbar_lie T, smul_smul, mul_comm] }
        have hlt : N.toSubmodule < N'.toSubmodule := by
          refine lt_of_le_of_ne ?_ ?_
          · intro u hu
            rw [Submodule.mem_comap, Submodule.mem_span_singleton]
            refine ⟨0, ?_⟩
            have h0 : qN u = 0 := (LieSubmodule.Quotient.mk_eq_zero N).mpr hu
            rw [zero_smul, h0]
          · intro heq
            obtain ⟨w, hw⟩ := N.toSubmodule.mkQ_surjective (wbar : M ⧸ N)
            have hwq : qN w = (wbar : M ⧸ N) := hw
            have hw' : w ∈ N'.toSubmodule := by
              rw [Submodule.mem_comap, Submodule.mem_span_singleton]
              exact ⟨1, by rw [one_smul]; exact hwq.symm⟩
            rw [← heq] at hw'
            exact hwbar0 (hwq ▸ (LieSubmodule.Quotient.mk_eq_zero N).mpr hw')
        have hfin_lt : Module.finrank K N < Module.finrank K N' :=
          Submodule.finrank_lt_finrank_of_lt hlt
        have hN' : Module.finrank K M - Module.finrank K N' ≤ r := by omega
        let f' : Fin r → M := fun i ↦ f i.succ
        have hmem' : ((List.ofFn (fun i ↦ mulL K M (f' i))).prod) v ∈ N' := ih N' hN' f' v
        have hprod : ((List.ofFn (fun i ↦ mulL K M (f i))).prod) v =
            mulL K M (f 0) (((List.ofFn (fun i ↦ mulL K M (f' i))).prod) v) := by
          rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp]
        rw [hprod]
        have hq : LieSubmodule.Quotient.mk' N
            (mulL K M (f 0) (((List.ofFn (fun i ↦ mulL K M (f' i))).prod) v)) = 0 := by
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_comap.mp hmem')
          let Tf0 : 𝔤 := ⟨mulL K M (f 0), mulL_mem_mulLieAlg K M (f 0)⟩
          have hlie : LieSubmodule.Quotient.mk' N
              (mulL K M (f 0) (((List.ofFn (fun i ↦ mulL K M (f' i))).prod) v)) =
              ⁅Tf0, qN (((List.ofFn (fun i ↦ mulL K M (f' i))).prod) v)⁆ :=
            (LieSubmodule.Quotient.mk' N).map_lie Tf0 _
          rw [hlie, ← hc, lie_smul, hwbar_lie Tf0, hχ_mulL (f 0), zero_smul, smul_zero]
        exact (LieSubmodule.Quotient.mk_eq_zero N).mp hq
  refine PaperLib.NonAssocRing.isNilpotent_of_forall_mulOp_prod_eq_zero
    (m := Module.finrank K M) fun T hT ↦ ?_
  have hmul : ∀ i : Fin (Module.finrank K M),
      ∃ (ε : K) (x : M), T i = ε • LinearMap.mulLeft K (MalcevBracketRing.of x) := by
    intro i
    obtain ⟨z, hz | hz⟩ := hT i
    · exact ⟨1, MalcevBracketRing.toMalcev z, by simp [hz]⟩
    · exact ⟨-1, MalcevBracketRing.toMalcev z, by rw [hz, mulRight_eq_neg_mulLeft]; simp⟩
  choose ε f hf using hmul
  have hprod_eq : ∀ (k : ℕ) (g : Fin k → K) (x : Fin k → M) (v : M),
      (List.ofFn (fun i ↦ g i • LinearMap.mulLeft K (MalcevBracketRing.of (x i)))).prod
        (MalcevBracketRing.of v) =
      (∏ i : Fin k, g i) • MalcevBracketRing.of
        ((List.ofFn (fun i ↦ mulL K M (x i))).prod v) := by
    intro k
    induction k with
    | zero => intro g x v; simp
    | succ k ihk =>
      intro g x v
      rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, ihk,
        List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, LinearMap.smul_apply, map_smul,
        Fin.prod_univ_succ, smul_smul, mulL_apply]
      rfl
  ext v
  have hfun : T = fun i ↦ ε i • LinearMap.mulLeft K (MalcevBracketRing.of (f i)) := funext hf
  rw [hfun]
  have hv_eq : v = MalcevBracketRing.of (MalcevBracketRing.toMalcev v) := rfl
  rw [hv_eq, hprod_eq]
  have hv0 : ((List.ofFn (fun i ↦ mulL K M (f i))).prod) (MalcevBracketRing.toMalcev v) = 0 := by
    have hmem := hstep (Module.finrank K M) ⊥ (by simp) f (MalcevBracketRing.toMalcev v)
    exact (LieSubmodule.mem_bot _).mp hmem
  rw [hv0, MalcevBracketRing.of_zero, smul_zero, LinearMap.zero_apply]

end SolvableImpliesNilpotent

/-! ### 2. Ordinary-derivation case ($n = 2$) via Cartan's criterion -/

section OrdinaryDerivation

private theorem isNilpotent_of_shift_eigenspace {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {S T : Module.End K V} (hSspan : ⨆ μ : K, S.eigenspace μ = ⊤)
    {c : K} (hc : c ≠ 0)
    (hT : ∀ (μ : K) (v : V), v ∈ S.eigenspace μ → T v ∈ S.eigenspace (μ + c)) :
    IsNilpotent T := by
  have hpow_mem : ∀ (k : ℕ) (μ : K) (v : V),
      v ∈ S.eigenspace μ → (T ^ k) v ∈ S.eigenspace (μ + (k : K) * c) := by
    intro k
    induction k with
    | zero => intro μ v hv; simpa using hv
    | succ k ih =>
      intro μ v hv
      rw [pow_succ', mul_apply_eq_comp]
      have h1 := hT (μ + (k : K) * c) ((T ^ k) v) (ih μ v hv)
      have heq : μ + (k : K) * c + c = μ + ((k + 1 : ℕ) : K) * c := by push_cast; ring
      rwa [heq] at h1
  let N := Module.finrank K V
  refine ⟨N + 1, ?_⟩
  rw [← LinearMap.ker_eq_top, eq_top_iff, ← hSspan]
  refine iSup_le fun μ v hv ↦ ?_
  rw [LinearMap.mem_ker]
  by_contra hne
  have hne_all : ∀ j : Fin (N + 1), (T ^ (j : ℕ)) v ≠ 0 := by
    intro j hj
    have hsub : N + 1 = (N + 1 - j.val) + j.val := by omega
    rw [hsub, pow_add, mul_apply_eq_comp, hj, map_zero] at hne
    exact hne rfl
  let ev : Fin (N + 1) → K := fun j ↦ μ + (j.val : K) * c
  have hev_inj : Function.Injective ev := by
    intro i j hij
    have h1 : ((i.val : K) - (j.val : K)) * c = 0 := by
      have : μ + (i.val : K) * c = μ + (j.val : K) * c := hij
      linear_combination this
    have h2 : (i.val : K) = (j.val : K) := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hc)
    exact Fin.ext (Nat.cast_injective h2)
  have hind : LinearIndependent K (fun j : Fin (N + 1) ↦ (T ^ j.val) v) := by
    have hindep : iSupIndep (fun j : Fin (N + 1) ↦ S.eigenspace (ev j)) :=
      (Module.End.eigenspaces_iSupIndep S).comp hev_inj
    exact iSupIndep.linearIndependent _ hindep (fun j ↦ hpow_mem j.val μ v hv) hne_all
  have hle := hind.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  omega

private theorem isNilpotent_ad_end_of_isNilpotent {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {f : Module.End K V} (hf : IsNilpotent f) :
    IsNilpotent (LieAlgebra.ad K (Module.End K V) f) := by
  obtain ⟨m, hm⟩ := hf
  have hL : IsNilpotent (LinearMap.mulLeft K f) := ⟨m, by
    have hpow : ∀ k : ℕ, (LinearMap.mulLeft K f) ^ k = LinearMap.mulLeft K (f ^ k) := fun k ↦ by
      induction k with
      | zero => ext g; simp
      | succ k ih =>
        ext g
        rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
          LinearMap.mulLeft_apply, pow_succ', mul_assoc]
    rw [hpow m, hm]; ext g; simp⟩
  have hR : IsNilpotent (LinearMap.mulRight K f) := ⟨m, by
    have hpow : ∀ k : ℕ, (LinearMap.mulRight K f) ^ k = LinearMap.mulRight K (f ^ k) := fun k ↦ by
      induction k with
      | zero => ext g; simp
      | succ k ih =>
        ext g
        rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.mulRight_apply, LinearMap.mulRight_apply,
          LinearMap.mulRight_apply, pow_succ, mul_assoc]
    rw [hpow m, hm]; ext g; simp⟩
  have hcomm : Commute (LinearMap.mulLeft K f) (LinearMap.mulRight K f) := by
    ext g; simp [mul_assoc]
  have heq : LieAlgebra.ad K (Module.End K V) f =
      LinearMap.mulLeft K f - LinearMap.mulRight K f := by ext g x; rfl
  rw [heq]
  exact hcomm.isNilpotent_sub hL hR

private theorem isNilpotent_mul_of_commute_lie {K V : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {A B : Module.End K V} (hB : IsNilpotent B)
    (hCA : ⁅⁅A, B⁆, A⁆ = 0) (hCB : ⁅⁅A, B⁆, B⁆ = 0) :
    IsNilpotent (A * B) := by
  let C : Module.End K V := ⁅A, B⁆
  let Ssub : Submodule K (Module.End K V) := Submodule.span K ({A, B, C} : Set (Module.End K V))
  have hA_mem : A ∈ Ssub := Submodule.subset_span (by simp)
  have hB_mem : B ∈ Ssub := Submodule.subset_span (by simp)
  have hC_mem : C ∈ Ssub := Submodule.subset_span (by simp)
  have hlie_span : ∀ X ∈ Ssub, ∀ Y ∈ Ssub, ⁅X, Y⁆ ∈ K ∙ C := by
    intro X hX Y hY
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
      · intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy]
        · rw [lie_self]; exact zero_mem _
        · exact Submodule.mem_span_singleton.mpr ⟨1, by simp [C]⟩
        · rw [← lie_skew A C, hCA, neg_zero]; exact zero_mem _
        · rw [← lie_skew B A]; exact Submodule.mem_span_singleton.mpr ⟨-1, by simp [C]⟩
        · rw [lie_self]; exact zero_mem _
        · rw [← lie_skew B C, hCB, neg_zero]; exact zero_mem _
        · rw [hCA]; exact zero_mem _
        · rw [hCB]; exact zero_mem _
        · rw [lie_self]; exact zero_mem _
      · rw [lie_zero]; exact zero_mem _
      · intro u v _ _ hu hv; rw [lie_add]; exact add_mem hu hv
      · intro r u _ hu; rw [lie_smul]; exact Submodule.smul_mem _ r hu
    · rw [zero_lie]; exact zero_mem _
    · intro u v _ _ hu hv; rw [add_lie]; exact add_mem hu hv
    · intro r u _ hu; rw [smul_lie]; exact Submodule.smul_mem _ r hu
  let 𝔥 : LieSubalgebra K (Module.End K V) :=
    { toSubmodule := Ssub
      lie_mem' := fun {X Y} hX hY ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hlie_span X hX Y hY)
        rw [← hc]
        exact Ssub.smul_mem c hC_mem }
  have hsolv : LieAlgebra.IsSolvable 𝔥 := by
    refine ⟨⟨2, ?_⟩⟩
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero, eq_bot_iff]
    rw [LieSubmodule.lie_le_iff]
    intro X hX Y hY
    let M₁ : LieIdeal ℤ 𝔥 :=
      { carrier := {Z : 𝔥 | Z.val ∈ K ∙ C}
        zero_mem' := by change (0 : Module.End K V) ∈ K ∙ C; exact zero_mem _
        add_mem' := fun {u v} hu hv ↦ by change u.val + v.val ∈ K ∙ C; exact add_mem hu hv
        smul_mem' := fun n u hu ↦ by change n • u.val ∈ K ∙ C; exact zsmul_mem hu n
        lie_mem := fun {u v} _ ↦ hlie_span u.val u.property v.val v.property }
    have hD1_le : ⁅(⊤ : LieIdeal ℤ 𝔥), (⊤ : LieIdeal ℤ 𝔥)⁆ ≤ M₁ := by
      rw [LieSubmodule.lie_le_iff]
      intro u _ v _
      exact hlie_span u.val u.property v.val v.property
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp (hD1_le hX)
    obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp (hD1_le hY)
    rw [LieSubmodule.mem_bot]
    apply Subtype.ext
    change ⁅(X : Module.End K V), (Y : Module.End K V)⁆ = 0
    rw [← hc₁, ← hc₂, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  have hstep : ∀ (r : ℕ) (N : LieSubmodule K 𝔥 V),
      Module.finrank K V - Module.finrank K N ≤ r →
      ∀ v : V, ((A * B) ^ r) v ∈ N := by
    intro r
    induction r with
    | zero =>
      intro N hN v
      have htop : N = ⊤ := by
        have hle : Module.finrank K V ≤ Module.finrank K N := Nat.sub_eq_zero_iff_le.mp (by omega)
        have hsub : N.toSubmodule = ⊤ :=
          Submodule.eq_top_of_finrank_eq
            (le_antisymm (Submodule.finrank_le N.toSubmodule) hle)
        exact eq_top_iff.mpr fun x _ ↦ by
          change x ∈ N.toSubmodule; rw [hsub]; exact Submodule.mem_top
      rw [htop]; exact LieSubmodule.mem_top _
    | succ r ih =>
      intro N hN v
      by_cases htop : N = ⊤
      · rw [htop]; exact LieSubmodule.mem_top _
      · have hnt : Nontrivial (V ⧸ N) := by
          obtain ⟨x, hx⟩ : ∃ x : V, x ∉ N := by
            by_contra hall; push Not at hall; exact htop (eq_top_iff.mpr fun x _ ↦ hall x)
          exact ⟨⟨LieSubmodule.Quotient.mk' N x, 0, fun h0 ↦
            hx ((LieSubmodule.Quotient.mk_eq_zero N).mp h0)⟩⟩
        obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable K 𝔥 (V ⧸ N)
        obtain ⟨wbar, hwbar_ne⟩ := exists_ne (0 : LieModule.weightSpace (V ⧸ N) χ)
        have hwbar0 : (wbar : V ⧸ N) ≠ 0 := fun h ↦ hwbar_ne (Subtype.ext h)
        have hwbar_lie : ∀ T : 𝔥, ⁅T, (wbar : V ⧸ N)⁆ = χ T • (wbar : V ⧸ N) := fun T ↦ by
          have hmem := wbar.property; rw [LieModule.mem_weightSpace] at hmem; exact hmem T
        have hχ_nil : ∀ (T : 𝔥), IsNilpotent (T : Module.End K V) → χ T = 0 := by
          intro T hTnil
          obtain ⟨k, hk⟩ := hTnil
          have hpow : ∀ j : ℕ, ((LieModule.toEnd K 𝔥 (V ⧸ N) T) ^ j) (wbar : V ⧸ N) =
              (χ T) ^ j • (wbar : V ⧸ N) := by
            intro j
            induction j with
            | zero => simp
            | succ j ihj =>
              rw [pow_succ', mul_apply_eq_comp, ihj, map_smul]
              change (χ T) ^ j • ⁅T, (wbar : V ⧸ N)⁆ = _
              rw [hwbar_lie T, smul_smul, pow_succ]
          obtain ⟨w, hw⟩ := N.toSubmodule.mkQ_surjective (wbar : V ⧸ N)
          have hw' : LieSubmodule.Quotient.mk' N w = (wbar : V ⧸ N) := hw
          have hq : ∀ j : ℕ, ((LieModule.toEnd K 𝔥 (V ⧸ N) T) ^ j)
              (LieSubmodule.Quotient.mk' N w) =
              LieSubmodule.Quotient.mk' N (((T : Module.End K V) ^ j) w) := by
            intro j
            induction j with
            | zero => simp
            | succ j ihj =>
              rw [pow_succ', mul_apply_eq_comp, ihj, pow_succ', mul_apply_eq_comp]; rfl
          have hkill : (χ T) ^ k • (wbar : V ⧸ N) = 0 := by
            rw [← hpow k, ← hw', hq k, hk, LinearMap.zero_apply, map_zero]
          exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hkill).resolve_right hwbar0)
        have hχB : χ ⟨B, hB_mem⟩ = 0 := hχ_nil ⟨B, hB_mem⟩ hB
        let qN : V →ₗ[K] (V ⧸ N) := (LieSubmodule.Quotient.mk' N).toLinearMap
        let N' : LieSubmodule K 𝔥 V :=
          { toSubmodule := (K ∙ (wbar : V ⧸ N)).comap qN
            lie_mem := by
              intro T u hu
              change u ∈ (K ∙ (wbar : V ⧸ N)).comap qN at hu
              change ⁅T, u⁆ ∈ (K ∙ (wbar : V ⧸ N)).comap qN
              rw [Submodule.mem_comap, Submodule.mem_span_singleton] at hu ⊢
              obtain ⟨c, hc⟩ := hu
              refine ⟨c * χ T, ?_⟩
              have hlie : qN ⁅T, u⁆ = ⁅T, qN u⁆ :=
                (LieSubmodule.Quotient.mk' N).map_lie T u
              rw [hlie, ← hc, lie_smul, hwbar_lie T, smul_smul, mul_comm] }
        have hlt : N.toSubmodule < N'.toSubmodule := by
          refine lt_of_le_of_ne ?_ ?_
          · intro u hu
            rw [Submodule.mem_comap, Submodule.mem_span_singleton]
            refine ⟨0, ?_⟩
            have h0 : qN u = 0 := (LieSubmodule.Quotient.mk_eq_zero N).mpr hu
            rw [zero_smul, h0]
          · intro heq
            obtain ⟨w, hw⟩ := N.toSubmodule.mkQ_surjective (wbar : V ⧸ N)
            have hwq : qN w = (wbar : V ⧸ N) := hw
            have hw' : w ∈ N'.toSubmodule := by
              rw [Submodule.mem_comap, Submodule.mem_span_singleton]
              exact ⟨1, by rw [one_smul]; exact hwq.symm⟩
            rw [← heq] at hw'
            exact hwbar0 (hwq ▸ (LieSubmodule.Quotient.mk_eq_zero N).mpr hw')
        have hfin_lt : Module.finrank K N < Module.finrank K N' :=
          Submodule.finrank_lt_finrank_of_lt hlt
        have hmem' : ((A * B) ^ r) v ∈ N' := ih N' (by omega) v
        rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_comap.mp hmem')
        have hB_in : B (((A * B) ^ r) v) ∈ N := by
          have hq : LieSubmodule.Quotient.mk' N (B (((A * B) ^ r) v)) = 0 := by
            have hlie : LieSubmodule.Quotient.mk' N (B (((A * B) ^ r) v)) =
                ⁅(⟨B, hB_mem⟩ : 𝔥), qN (((A * B) ^ r) v)⁆ :=
              (LieSubmodule.Quotient.mk' N).map_lie ⟨B, hB_mem⟩ _
            rw [hlie, ← hc, lie_smul, hwbar_lie ⟨B, hB_mem⟩, hχB, zero_smul, smul_zero]
          exact (LieSubmodule.Quotient.mk_eq_zero N).mp hq
        exact N.lie_mem (x := ⟨A, hA_mem⟩) hB_in
  refine ⟨Module.finrank K V, ?_⟩
  ext v
  exact (LieSubmodule.mem_bot _).mp (hstep (Module.finrank K V) ⊥ (by simp) v)

/-- If a finite-dimensional Malcev algebra `M` over an algebraically closed field of
characteristic zero admits an invertible diagonalizable derivation `S`, then `mulLieAlg K M` is
solvable (by Cartan's criterion). -/
theorem isSolvable_mulLieAlg_of_isUnit_der {K M : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [MalcevRing M] [MalcevAlgebra K M] [FiniteDimensional K M]
    {S : Module.End K M} (hSder : IsDer S) (hSu : IsUnit S)
    (hSspan : ⨆ μ : K, S.eigenspace μ = ⊤) :
    LieAlgebra.IsSolvable (mulLieAlg K M) := by
  have hker0 : ∀ x : M, S x = 0 → x = 0 := by
    intro x hx
    obtain ⟨u, hu⟩ := hSu
    have h1 : (↑u⁻¹ : Module.End K M) (S x) = x := by
      have : (↑u⁻¹ : Module.End K M) * S = 1 := by rw [← hu]; exact Units.inv_mul u
      simpa [mul_apply_eq_comp] using LinearMap.congr_fun this x
    rw [← h1, hx, map_zero]
  have hlie_eig : ∀ {l μ : K} {x y : M},
      x ∈ S.eigenspace l → y ∈ S.eigenspace μ → ⁅x, y⁆ ∈ S.eigenspace (l + μ) := by
    intro l μ x y hx hy
    rw [Module.End.mem_eigenspace_iff] at hx hy ⊢
    rw [hSder x y, hx, hy, MalcevAlgebra.smul_lie, MalcevAlgebra.lie_smul, add_smul]
  have hinnerD_eig : ∀ {l μ ν : K} {a b z : M},
      a ∈ S.eigenspace l → b ∈ S.eigenspace μ → z ∈ S.eigenspace ν →
      innerD K M a b z ∈ S.eigenspace (l + μ + ν) := by
    intro l μ ν a b z ha hb hz
    rw [innerD_apply]
    have h1 : ⁅a, ⁅b, z⁆⁆ ∈ S.eigenspace (l + μ + ν) := by
      have := hlie_eig ha (hlie_eig hb hz); rwa [← add_assoc] at this
    have h2 : ⁅b, ⁅a, z⁆⁆ ∈ S.eigenspace (l + μ + ν) := by
      have := hlie_eig hb (hlie_eig ha hz)
      have heq : μ + (l + ν) = l + μ + ν := by ring
      rwa [heq] at this
    have h3 : ⁅⁅a, b⁆, z⁆ ∈ S.eigenspace (l + μ + ν) := hlie_eig (hlie_eig ha hb) hz
    exact Submodule.add_mem _ (Submodule.sub_mem _ h1 h2) h3
  have hmulL_nil : ∀ {l : K} {x : M}, x ∈ S.eigenspace l → IsNilpotent (mulL K M x) := by
    intro l x hx
    by_cases hl : l = 0
    · subst hl
      rw [Module.End.mem_eigenspace_iff, zero_smul] at hx
      rw [hker0 x hx, map_zero]; exact IsNilpotent.zero
    · exact isNilpotent_of_shift_eigenspace hSspan hl fun μ v hv ↦ by
        rw [mulL_apply]; have := hlie_eig hx hv; rwa [add_comm] at this
  have htr_LL : ∀ x y : M, LinearMap.trace K M (mulL K M x * mulL K M y) = 0 := by
    have hker_y : ∀ {l : K} {x : M}, x ∈ S.eigenspace l →
        ∀ y : M, LinearMap.trace K M (mulL K M x * mulL K M y) = 0 := by
      intro l x hx y
      let φ : M →ₗ[K] K :=
        { toFun := fun z ↦ LinearMap.trace K M (mulL K M x * mulL K M z)
          map_add' := fun z₁ z₂ ↦ by simp [map_add, mul_add]
          map_smul' := fun r z ↦ by simp [map_smul] }
      have hker : LinearMap.ker φ = ⊤ := by
        rw [eq_top_iff, ← hSspan]
        refine iSup_le fun μ z hz ↦ ?_
        rw [LinearMap.mem_ker]
        change LinearMap.trace K M (mulL K M x * mulL K M z) = 0
        by_cases hsum : l + μ = 0
        · have hxz0 : ⁅x, z⁆ = 0 := by
            have hmem := hlie_eig hx hz
            rw [hsum, Module.End.mem_eigenspace_iff, zero_smul] at hmem
            exact hker0 _ hmem
          have hC : ⁅mulL K M x, mulL K M z⁆ = innerD K M x z := by
            rw [lie_mulL_mulL, hxz0, map_zero, sub_zero]
          have hCA : ⁅⁅mulL K M x, mulL K M z⁆, mulL K M x⁆ = 0 := by
            rw [hC, lie_isDer_mulL (innerD_isDer K M x z) x]
            have h0 : innerD K M x z x = 0 := by
              rw [innerD_apply, MalcevRing.lie_skew z x, hxz0, neg_zero, MalcevRing.lie_zero,
                MalcevRing.lie_self, MalcevRing.lie_zero, sub_zero, MalcevRing.zero_lie, add_zero]
            rw [h0, map_zero]
          have hCB : ⁅⁅mulL K M x, mulL K M z⁆, mulL K M z⁆ = 0 := by
            rw [hC, lie_isDer_mulL (innerD_isDer K M x z) z]
            have h0 : innerD K M x z z = 0 := by
              rw [innerD_apply, MalcevRing.lie_self, MalcevRing.lie_zero, hxz0,
                MalcevRing.lie_zero, sub_zero, MalcevRing.zero_lie, add_zero]
            rw [h0, map_zero]
          have hnil := isNilpotent_mul_of_commute_lie (hmulL_nil hz) hCA hCB
          exact (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
        · have hnil : IsNilpotent (mulL K M x * mulL K M z) :=
            isNilpotent_of_shift_eigenspace hSspan hsum fun ν v hv ↦ by
              rw [mul_apply_eq_comp, mulL_apply, mulL_apply]
              have := hlie_eig hx (hlie_eig hz hv)
              have heq : l + (μ + ν) = ν + (l + μ) := by ring
              rwa [heq] at this
          exact (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
      exact LinearMap.mem_ker.mp (hker ▸ Submodule.mem_top : y ∈ LinearMap.ker φ)
    intro x y
    let ψ : M →ₗ[K] K :=
      { toFun := fun z ↦ LinearMap.trace K M (mulL K M z * mulL K M y)
        map_add' := fun z₁ z₂ ↦ by simp [map_add, add_mul]
        map_smul' := fun r z ↦ by simp [map_smul] }
    have hker_x : LinearMap.ker ψ = ⊤ := by
      rw [eq_top_iff, ← hSspan]
      refine iSup_le fun l z hz ↦ ?_
      rw [LinearMap.mem_ker]
      exact hker_y hz y
    exact LinearMap.mem_ker.mp (hker_x ▸ Submodule.mem_top : x ∈ LinearMap.ker ψ)
  have htr_DL : ∀ a b c : M, LinearMap.trace K M (innerD K M a b * mulL K M c) = 0 := by
    have htr_eig : ∀ {l μ ν : K} {a b c : M},
        a ∈ S.eigenspace l → b ∈ S.eigenspace μ → c ∈ S.eigenspace ν →
        LinearMap.trace K M (innerD K M a b * mulL K M c) = 0 := by
      intro l μ ν a b c ha hb hc
      by_cases hsum : l + μ + ν = 0
      · have h0 : innerD K M a b c = 0 := by
          have hmem := hinnerD_eig ha hb hc
          rw [hsum, Module.End.mem_eigenspace_iff, zero_smul] at hmem
          exact hker0 _ hmem
        have hcomm : Commute (innerD K M a b) (mulL K M c) := by
          have hlie : ⁅innerD K M a b, mulL K M c⁆ = 0 := by
            rw [lie_isDer_mulL (innerD_isDer K M a b) c, h0, map_zero]
          exact sub_eq_zero.mp hlie
        exact (LinearMap.isNilpotent_trace_of_isNilpotent
          (hcomm.isNilpotent_mul_left (hmulL_nil hc))).eq_zero
      · have hnil : IsNilpotent (innerD K M a b * mulL K M c) :=
          isNilpotent_of_shift_eigenspace hSspan hsum fun ρ v hv ↦ by
            rw [mul_apply_eq_comp, mulL_apply]
            have := hinnerD_eig ha hb (hlie_eig hc hv)
            have heq : l + μ + (ν + ρ) = ρ + (l + μ + ν) := by ring
            rwa [heq] at this
        exact (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
    have htr_bc : ∀ {l μ : K} {a b : M},
        a ∈ S.eigenspace l → b ∈ S.eigenspace μ →
        ∀ c : M, LinearMap.trace K M (innerD K M a b * mulL K M c) = 0 := by
      intro l μ a b ha hb c
      let φ : M →ₗ[K] K :=
        { toFun := fun z ↦ LinearMap.trace K M (innerD K M a b * mulL K M z)
          map_add' := fun z₁ z₂ ↦ by simp [map_add, mul_add]
          map_smul' := fun r z ↦ by simp [map_smul] }
      have hker : LinearMap.ker φ = ⊤ := by
        rw [eq_top_iff, ← hSspan]
        refine iSup_le fun ν z hz ↦ ?_
        rw [LinearMap.mem_ker]; exact htr_eig ha hb hz
      exact LinearMap.mem_ker.mp (hker ▸ Submodule.mem_top : c ∈ LinearMap.ker φ)
    have htr_a : ∀ {l : K} {a : M}, a ∈ S.eigenspace l →
        ∀ b c : M, LinearMap.trace K M (innerD K M a b * mulL K M c) = 0 := by
      intro l a ha b c
      let φ : M →ₗ[K] K :=
        { toFun := fun y ↦ LinearMap.trace K M (innerD K M a y * mulL K M c)
          map_add' := fun y₁ y₂ ↦ by
            have hadd : innerD K M a (y₁ + y₂) = innerD K M a y₁ + innerD K M a y₂ := by
              rw [innerD_skew K M a, innerD_add_left, innerD_skew K M y₁, innerD_skew K M y₂]
              abel
            rw [hadd, add_mul, map_add]
          map_smul' := fun r y ↦ by
            have hsmul : innerD K M a (r • y) = r • innerD K M a y := by
              rw [innerD_skew K M a, innerD_smul_left, innerD_skew K M y, smul_neg, neg_neg]
            rw [hsmul, smul_mul_assoc, map_smul, RingHom.id_apply] }
      have hker : LinearMap.ker φ = ⊤ := by
        rw [eq_top_iff, ← hSspan]
        refine iSup_le fun μ y hy ↦ ?_
        rw [LinearMap.mem_ker]; exact htr_bc ha hy c
      exact LinearMap.mem_ker.mp (hker ▸ Submodule.mem_top : b ∈ LinearMap.ker φ)
    intro a b c
    let φ : M →ₗ[K] K :=
      { toFun := fun x ↦ LinearMap.trace K M (innerD K M x b * mulL K M c)
        map_add' := fun x₁ x₂ ↦ by rw [innerD_add_left, add_mul, map_add]
        map_smul' := fun r x ↦ by
          rw [innerD_smul_left, smul_mul_assoc, map_smul, RingHom.id_apply] }
    have hker : LinearMap.ker φ = ⊤ := by
      rw [eq_top_iff, ← hSspan]
      refine iSup_le fun l x hx ↦ ?_
      rw [LinearMap.mem_ker]; exact htr_a hx b c
    exact LinearMap.mem_ker.mp (hker ▸ Submodule.mem_top : a ∈ LinearMap.ker φ)
  have htr_DD : ∀ a b c d : M, LinearMap.trace K M (innerD K M a b * innerD K M c d) = 0 := by
    intro a b c d
    rw [innerD_eq_lie_add K M a b, add_mul, map_add]
    have h1 : LinearMap.trace K M (⁅mulL K M a, mulL K M b⁆ * innerD K M c d) = 0 := by
      have hassoc : LinearMap.trace K M (⁅mulL K M a, mulL K M b⁆ * innerD K M c d) =
          LinearMap.trace K M (mulL K M a * ⁅mulL K M b, innerD K M c d⁆) := by
        change LinearMap.trace K M
            ((mulL K M a * mulL K M b - mulL K M b * mulL K M a) * innerD K M c d) =
          LinearMap.trace K M
            (mulL K M a * (mulL K M b * innerD K M c d - innerD K M c d * mulL K M b))
        rw [sub_mul, mul_sub, map_sub, map_sub, mul_assoc, mul_assoc]
        congr 1
        rw [LinearMap.trace_mul_comm K (mulL K M b), mul_assoc]
      rw [hassoc, ← lie_skew (mulL K M b) (innerD K M c d),
        lie_isDer_mulL (innerD_isDer K M c d) b, mul_neg, map_neg, htr_LL, neg_zero]
    have h2 : LinearMap.trace K M (mulL K M ⁅a, b⁆ * innerD K M c d) = 0 := by
      rw [LinearMap.trace_mul_comm]; exact htr_DL c d ⁅a, b⁆
    rw [h1, h2, add_zero]
  have htr_all : ∀ T₁ ∈ mulLieAlg K M, ∀ T₂ ∈ mulLieAlg K M,
      LinearMap.trace K M (T₁ * T₂) = 0 := by
    intro T₁ hT₁ T₂ hT₂
    obtain ⟨a, D₁, hD₁, rfl⟩ := exists_mulL_add_innerDer K M hT₁
    obtain ⟨b, D₂, hD₂, rfl⟩ := exists_mulL_add_innerDer K M hT₂
    rw [innerDerSubmodule_eq_span] at hD₁ hD₂
    rw [add_mul, mul_add, mul_add, map_add, map_add, map_add, htr_LL a b, zero_add]
    have h12 : LinearMap.trace K M (mulL K M a * D₂) = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hD₂
      · rintro _ ⟨c, d, rfl⟩; rw [LinearMap.trace_mul_comm]; exact htr_DL c d a
      · simp
      · intro u v _ _ hu hv; rw [mul_add, map_add, hu, hv, add_zero]
      · intro r u _ hu; rw [mul_smul_comm, map_smul, hu, smul_zero]
    have h21 : LinearMap.trace K M (D₁ * mulL K M b) = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hD₁
      · rintro _ ⟨c, d, rfl⟩; exact htr_DL c d b
      · simp
      · intro u v _ _ hu hv; rw [add_mul, map_add, hu, hv, add_zero]
      · intro r u _ hu; rw [smul_mul_assoc, map_smul, hu, smul_zero]
    have h22 : LinearMap.trace K M (D₁ * D₂) = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hD₁
      · rintro _ ⟨c₁, d₁, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hD₂
        · rintro _ ⟨c₂, d₂, rfl⟩; exact htr_DD c₁ d₁ c₂ d₂
        · simp
        · intro u v _ _ hu hv; rw [mul_add, map_add, hu, hv, add_zero]
        · intro r u _ hu; rw [mul_smul_comm, map_smul, hu, smul_zero]
      · simp
      · intro u v _ _ hu hv; rw [add_mul, map_add, hu, hv, add_zero]
      · intro r u _ hu; rw [smul_mul_assoc, map_smul, hu, smul_zero]
    rw [h12, h21, h22, add_zero, add_zero]
  let 𝔤 := mulLieAlg K M
  have htf : LieModule.traceForm K 𝔤 M = 0 := by
    ext T₁ T₂
    exact htr_all T₁.val T₁.property T₂.val T₂.property
  have hnil_mod : LieModule.IsNilpotent (LieAlgebra.derivedSeries K 𝔤 1) M :=
    LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero htf
  have hnil_der : LieRing.IsNilpotent (LieAlgebra.derivedSeries K 𝔤 1) := by
    rw [LieAlgebra.isNilpotent_iff_forall (R := K)]
    intro T
    have hTend : IsNilpotent (T.val.val : Module.End K M) :=
      (LieModule.isNilpotent_iff_forall' (R := K)).mp hnil_mod T
    obtain ⟨m, hm⟩ := isNilpotent_ad_end_of_isNilpotent hTend
    refine ⟨m, ?_⟩
    ext U
    have hpow : ∀ k : ℕ, (((LieAlgebra.ad K (LieAlgebra.derivedSeries K 𝔤 1) T) ^ k) U).val.val =
        ((LieAlgebra.ad K (Module.End K M) T.val.val) ^ k) U.val.val := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
        change ⁅T.val.val, (((LieAlgebra.ad K
            (LieAlgebra.derivedSeries K 𝔤 1) T) ^ k) U).val.val⁆ = _
        rw [ih]; rfl
    rw [hpow m, hm, LinearMap.zero_apply]; rfl
  let M₁ : LieIdeal ℤ 𝔤 :=
    { carrier := (LieAlgebra.derivedSeries K 𝔤 1 : Set 𝔤)
      zero_mem' := zero_mem _
      add_mem' := fun hu hv ↦ add_mem hu hv
      smul_mem' := fun n u hu ↦ zsmul_mem hu n
      lie_mem := fun {x y} hy ↦ (LieAlgebra.derivedSeries K 𝔤 1).lie_mem hy }
  have hsolv_M₁ : LieAlgebra.IsSolvable M₁ := by
    have hsolv_der : LieAlgebra.IsSolvable (LieAlgebra.derivedSeries K 𝔤 1) := inferInstance
    let e : M₁ ≃ₗ⁅ℤ⁆ (LieAlgebra.derivedSeries K 𝔤 1) :=
      { toFun := fun x ↦ ⟨x.val, x.property⟩
        invFun := fun x ↦ ⟨x.val, x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_lie' := fun {_ _} ↦ rfl }
    exact (LieAlgebra.solvable_iff_equiv_solvable e).mpr hsolv_der
  have hsolv_Q : LieAlgebra.IsSolvable (𝔤 ⧸ M₁) := by
    refine ⟨⟨1, ?_⟩⟩
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, eq_bot_iff, LieSubmodule.lie_le_iff]
    intro x _ y _
    obtain ⟨a, rfl⟩ := LieIdeal.surjective_mkQ M₁ x
    obtain ⟨b, rfl⟩ := LieIdeal.surjective_mkQ M₁ y
    rw [LieSubmodule.mem_bot, ← LieHom.map_lie, LieIdeal.mkQ_eq_zero]
    change ⁅a, b⁆ ∈ LieAlgebra.derivedSeries K 𝔤 1
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (LieSubmodule.mem_top b)
  exact LieAlgebra.isSolvable_of_isSolvable_ideal_quotient M₁ hsolv_M₁ hsolv_Q

end OrdinaryDerivation

end PaperLib.MalcevAlgebra

end
