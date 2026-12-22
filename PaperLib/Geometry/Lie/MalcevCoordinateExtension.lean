module

public import PaperLib.Geometry.Lie.Nilmanifold

import PaperLib.Dynamics.NilfactorGowers.MalcevGraded
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Geometry.Lie.Exponential.Smoothness

/-!
# Coordinate Rationality and Polynomial Extension for Adapted Mal'cev Bases

Pure coordinate-analytic machinery (under standard Lean axioms) for connected nilpotent smooth real
Lie groups equipped with a global smooth exponential inverse and a filtration-adapted basis:

1. **Filtration-Adapted Bases & Strict Upper-Triangularity**
   (`LieGroup.strict_of_adaptedBasis`, `LieGroup.exists_strict_basis_of_lowerCentral_eq_bot`):
   any basis adapted to a terminating lower central filtration has strictly upper-triangular
   structure constants, and every nilpotent Lie algebra of left-invariant derivations admits one.
2. **Smooth Second-Kind Coordinate Inverse** (`LieGroup.exists_smooth_malcevCoordPsi`):
   converts a smooth inverse `log` of `lieExp` into a global smooth inverse `ψ` of
   `QuotientGroup.malcevCoordInv X`.
3. **Rationality of Structure Constants from Integer Second-Kind Lattices**
   (`LieGroup.rational_malcevStructConst_of_intLattice`): if a subgroup $N \le G$ equals
   $\psi_{\mathcal{X}}^{-1}(\mathbb{Z}^d)$, downward induction on $\max(a, b)$ using integer group
   commutators $[\exp(m X_a), \exp(m X_b)] \in N$ proves $c_{a,b}^r \in \mathbb{Q}$.
4. **Polynomial Smooth Homomorphism Extension & Uniqueness**
   (`LieGroup.existsUnique_hom_extension_of_malcevCoord`): extends any homomorphism
   $\varphi \colon N_1 \to G_2$ from an integer second-kind lattice uniquely to a smooth Lie-group
   homomorphism $G_1 \to G_2$.

## References

* Charlotte Deconinck, Karel Dekimpe, *Nielsen numbers of affine n-valued maps on nilmanifolds*,
  arXiv:2304.04438 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Manifold Set TopologicalSpace Topology
open scoped ContDiff Manifold Pointwise commutatorElement

namespace LieGroup

/-! ### 1. Filtration-Adapted Bases and Smooth Second-Kind Coordinate Inverses -/

private lemma exists_basis_of_antitone_chain {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] :
    ∀ (n : ℕ) (U : Fin (n + 1) → Submodule ℝ V),
      Antitone U → U 0 = ⊤ → U (Fin.last n) = ⊥ →
      ∃ (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (cut : Fin (n + 1) → ℕ),
        (∀ i, cut i ≤ Module.finrank ℝ V) ∧
          ∀ i, U i = Submodule.span ℝ {v | ∃ r : Fin (Module.finrank ℝ V), cut i ≤ r.val ∧ v = b r}
  | 0, U, _, h0, hbot => by
    have htop_bot : (⊤ : Submodule ℝ V) = ⊥ := by rw [← h0, ← hbot, Fin.last_zero]
    have hsub : Subsingleton V :=
      (Submodule.subsingleton_iff ℝ).mp (subsingleton_iff_bot_eq_top.mp htop_bot.symm)
    have h0dim : Module.finrank ℝ V = 0 := Module.finrank_zero_of_subsingleton
    let b := Module.finBasis ℝ V
    refine ⟨b, fun _ ↦ 0, fun _ ↦ h0dim.symm ▸ le_rfl, fun i ↦ ?_⟩
    rw [Fin.eq_zero i, h0, show {v | ∃ r : Fin (Module.finrank ℝ V), 0 ≤ r.val ∧ v = b r} =
      Set.range b from Set.ext fun _ ↦ ⟨fun ⟨r, _, h⟩ ↦ ⟨r, h.symm⟩,
        fun ⟨r, h⟩ ↦ ⟨r, Nat.zero_le _, h.symm⟩⟩, b.span_eq]
  | n + 1, U, hanti, h0, hbot => by
    let W := U 1; obtain ⟨Q, hWQ⟩ := Submodule.exists_isCompl W; have hQW := hWQ.symm
    let U' : Fin (n + 1) → Submodule ℝ W := fun j ↦ (U j.succ).comap W.subtype
    have hanti' : Antitone U' :=
      fun _ _ h ↦ Submodule.comap_mono (hanti (Fin.succ_le_succ_iff.mpr h))
    have h0' : U' 0 = ⊤ := Submodule.comap_subtype_self W
    have hbot' : U' (Fin.last n) = ⊥ := by
      change (U (Fin.succ (Fin.last n))).comap W.subtype = ⊥
      rw [Fin.succ_last, hbot, Submodule.comap_bot, Submodule.ker_subtype]
    obtain ⟨bW, cutW, hcutW_le, hU'_eq⟩ := exists_basis_of_antitone_chain n U' hanti' h0' hbot'
    let bQ := Module.finBasis ℝ Q; let mQ := Module.finrank ℝ Q; let mW := Module.finrank ℝ W
    have hdim : mQ + mW = Module.finrank ℝ V := Submodule.finrank_add_eq_of_isCompl hQW
    let eIdx : Fin mQ ⊕ Fin mW ≃ Fin (Module.finrank ℝ V) := finSumFinEquiv.trans (finCongr hdim)
    let b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V :=
      ((bQ.prod bW).map (Submodule.prodEquivOfIsCompl Q W hQW)).reindex eIdx
    refine ⟨b, Fin.cases 0 (fun j ↦ mQ + cutW j), Fin.cases (Nat.zero_le _) (fun j ↦ by
      simpa [← hdim] using Nat.add_le_add_left (hcutW_le j) mQ), Fin.cases ?_ fun j ↦ ?_⟩
    · dsimp only [Fin.cases_zero]
      rw [h0, show {v | ∃ r : Fin (Module.finrank ℝ V), 0 ≤ r.val ∧ v = b r} = Set.range b from
        Set.ext fun _ ↦ ⟨fun ⟨r, _, h⟩ ↦ ⟨r, h.symm⟩, fun ⟨r, h⟩ ↦ ⟨r, Nat.zero_le _, h.symm⟩⟩,
        b.span_eq]
    · have hleW : U j.succ ≤ W := hanti (Fin.succ_le_succ_iff.mpr (Fin.zero_le j))
      have hmap : (U' j).map W.subtype = U j.succ := by
        rw [Submodule.map_comap_subtype, inf_eq_right.mpr hleW]
      rw [← hmap, hU'_eq j, Submodule.map_span]; congr 1; ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.coe_subtype]
      refine ⟨?_, ?_⟩
      · rintro ⟨w, ⟨s, hs, rfl⟩, rfl⟩
        exact ⟨eIdx (Sum.inr s), show mQ + cutW j ≤ mQ + s.val by omega, by simp [b, eIdx]⟩
      · rintro ⟨r, hr, rfl⟩
        have hr_ge : mQ ≤ r.val := le_trans (Nat.le_add_right _ _) hr
        let s : Fin mW := ⟨r.val - mQ, by have := r.isLt; omega⟩
        have hsum_inr : eIdx (Sum.inr s) = r := by ext; change mQ + (r.val - mQ) = r.val; omega
        refine ⟨bW s, ⟨s, Nat.le_sub_of_add_le' hr, rfl⟩, ?_⟩
        conv_rhs => rw [← hsum_inr]; simp [b]

/-- Any basis adapted to the lower central filtration of a nilpotent Lie algebra of left-invariant
derivations has strictly upper-triangular structure constants (`c a b r = 0` for `r ≤ max a b`). -/
theorem strict_of_adaptedBasis {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hadapt : ∀ i : ℕ, ∃ j ≤ d,
      (LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) i).toSubmodule =
        QuotientGroup.malcevTailSpan X j)
    {s : ℕ}
    (hbot :
      (LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) (s + 1)).toSubmodule =
        ⊥) :
    ∀ a b r : Fin d, r ≤ max a b → QuotientGroup.malcevStructConst X a b r = 0 := by
  classical
  choose c hc_le hc_eq using hadapt
  have hc1 : c 1 = 0 := by
    by_contra hne; have hpos := Nat.pos_of_ne_zero hne
    have hd_pos := lt_of_lt_of_le hpos (hc_le 1)
    have hmem : X ⟨0, hd_pos⟩ ∈ QuotientGroup.malcevTailSpan X (c 1) := by rw [← hc_eq 1]; trivial
    simpa using (mem_malcevTailSpan_iff_repr X (c 1) _).mp hmem ⟨0, hd_pos⟩ hpos
  have hc_end : c (s + 1) = d := by
    by_contra hne
    have hlt : c (s + 1) < d := lt_of_le_of_ne (hc_le (s + 1)) hne
    have hmem : X ⟨c (s + 1), hlt⟩ ∈ QuotientGroup.malcevTailSpan X (c (s + 1)) :=
      QuotientGroup.basis_mem_malcevTailSpan X le_rfl
    rw [← hc_eq (s + 1), hbot, Submodule.mem_bot] at hmem
    exact X.ne_zero ⟨c (s + 1), hlt⟩ hmem
  intro a b r hr
  let S := (Finset.Icc 1 (s + 1)).filter (fun i ↦ c i ≤ max a.val b.val)
  have hS1 : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by
    rw [hc1]; exact Nat.zero_le _⟩
  let k := S.max' ⟨1, hS1⟩
  have hk_mem := Finset.max'_mem S ⟨1, hS1⟩
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1).1
  have hck : c k ≤ max a.val b.val := (Finset.mem_filter.mp hk_mem).2
  have hks : k < s + 1 := by
    rcases lt_or_eq_of_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1).2 with h | h
    · exact h
    · exfalso; have hck' : c (s + 1) ≤ max a.val b.val := h ▸ hck
      rw [hc_end] at hck'; have := max_lt a.isLt b.isLt; omega
  have hck1 : max a.val b.val < c (k + 1) := by
    by_contra hle; exact absurd (Finset.le_max' S (k + 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, not_lt.mp hle⟩)) (Nat.not_succ_le_self k)
  have hbr_mem : ⁅X a, X b⁆ ∈ QuotientGroup.malcevTailSpan X (c (k + 1)) := by
    rw [← hc_eq (k + 1), LieSubmodule.mem_toSubmodule,
      LieAlgebra.lowerCentralFiltration_succ_of_pos hk1]
    rcases le_max_iff.mp hck with ha | hb
    · rw [← lie_skew]; exact neg_mem (LieSubmodule.lie_mem_lie trivial (by
        rw [← LieSubmodule.mem_toSubmodule, hc_eq k]
        exact QuotientGroup.basis_mem_malcevTailSpan X ha))
    · exact LieSubmodule.lie_mem_lie trivial (by
        rw [← LieSubmodule.mem_toSubmodule, hc_eq k]
        exact QuotientGroup.basis_mem_malcevTailSpan X hb)
  exact (mem_malcevTailSpan_iff_repr X (c (k + 1)) _).mp hbr_mem r
    ((Fin.le_def.mp hr).trans_lt (by simpa using hck1))

/-- Existence of a filtration-adapted basis with strictly upper-triangular structure constants
whenever $\gamma_{s+1}(\mathfrak{g}) = 0$. -/
theorem exists_strict_basis_of_lowerCentral_eq_bot (d : ℕ) (G : Type*) [Group G]
    [TopologicalSpace G] [T2Space G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] {s : ℕ}
    (hbot :
      (LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) (s + 1)).toSubmodule =
        ⊥) :
    ∃ X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G),
      (∀ i : ℕ, ∃ j ≤ d,
        (LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) i).toSubmodule =
          QuotientGroup.malcevTailSpan X j) ∧
      ∀ a b r : Fin d, r ≤ max a b → QuotientGroup.malcevStructConst X a b r = 0 := by
  classical
  let L := LeftInvariantDerivation (𝓡 d) G
  let _ : BoundarylessManifold (𝓡 d) G := ContMDiffMul.boundarylessManifold
  let _ : FiniteDimensional ℝ L :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let U : Fin (s + 2) → Submodule ℝ L :=
    fun i ↦ (LieAlgebra.lowerCentralFiltration ℝ L i.val).toSubmodule
  obtain ⟨b, cut, hcut_le, hU_eq⟩ := exists_basis_of_antitone_chain (s + 1) U
    (fun _ _ h ↦ LieAlgebra.antitone_lowerCentralFiltration _ _ h) rfl hbot
  have hfin : Module.finrank ℝ L = d :=
    (finrank_leftInvariantDerivation_eq_modelVectorSpace (I := 𝓡 d) (G := G)
      BoundarylessManifold.isInteriorPoint).trans finrank_euclideanSpace_fin
  let X : Module.Basis (Fin d) ℝ L := b.reindex (finCongr hfin)
  have hspan_tail : ∀ j : ℕ, Submodule.span ℝ {v | ∃ r : Fin (Module.finrank ℝ L),
      j ≤ r.val ∧ v = b r} = QuotientGroup.malcevTailSpan X j := fun j ↦ by
    rw [QuotientGroup.malcevTailSpan_def]; congr 1; ext v
    exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨finCongr hfin r, by simpa using hr, by simpa [X] using h⟩,
      fun ⟨r, hr, h⟩ ↦ ⟨(finCongr hfin).symm r, by simpa using hr, by simpa [X] using h⟩⟩
  let c : ℕ → ℕ := fun i ↦ if hi : i < s + 2 then cut ⟨i, hi⟩ else d
  have hc_eq : ∀ i, (LieAlgebra.lowerCentralFiltration ℝ L i).toSubmodule =
      QuotientGroup.malcevTailSpan X (c i) := fun i ↦ by
    dsimp only [c]; split_ifs with hi
    · exact (hU_eq ⟨i, hi⟩).trans (hspan_tail _)
    · have hle : (LieAlgebra.lowerCentralFiltration ℝ L i).toSubmodule ≤
          (LieAlgebra.lowerCentralFiltration ℝ L (s + 1)).toSubmodule :=
        LieAlgebra.antitone_lowerCentralFiltration _ _ (by omega)
      rw [hbot] at hle; exact le_antisymm (hle.trans (by simp)) (by simp)
  have hadapt : ∀ i : ℕ, ∃ j ≤ d,
      (LieAlgebra.lowerCentralFiltration ℝ L i).toSubmodule = QuotientGroup.malcevTailSpan X j :=
    fun i ↦ ⟨c i, by dsimp only [c]; split_ifs with hi; exacts [hfin ▸ hcut_le _, le_rfl], hc_eq i⟩
  exact ⟨X, hadapt, strict_of_adaptedBasis hadapt hbot⟩

private lemma contDiff_mvPolynomial_eval_pi {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add _ _ ih₁ ih₂ => simpa only [map_add] using ih₁.add ih₂
  | mul_X p i ih =>
    have hfn : (fun x : Fin d → ℝ ↦ MvPolynomial.eval x (p * MvPolynomial.X i)) =
        fun x : Fin d → ℝ ↦ MvPolynomial.eval x p • x i :=
      funext fun x ↦ by rw [map_mul, MvPolynomial.eval_X, smul_eq_mul]
    rw [hfn]
    exact ih.smul (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)

/-- Given a strictly upper-triangular basis `X` and a smooth two-sided inverse `log` of `lieExp`,
`malcevCoordInv X` admits a global smooth two-sided inverse `ψ : G → (Fin d → ℝ)`. -/
theorem exists_smooth_malcevCoordPsi {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [T2Space G] [SecondCountableTopology G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G]
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hstrict : ∀ a b r : Fin d, r ≤ max a b → QuotientGroup.malcevStructConst X a b r = 0)
    {log : G → LeftInvariantDerivation (𝓡 d) G}
    (hlog_smooth : ContMDiff (𝓡 d) 𝓘(ℝ, LeftInvariantDerivation (𝓡 d) G) ∞ log)
    (hleft : Function.LeftInverse log (lieExp (I := 𝓡 d) (G := G)))
    (hright : Function.RightInverse log (lieExp (I := 𝓡 d) (G := G))) :
    ∃ ψ : G → (Fin d → ℝ),
      ContMDiff (𝓡 d) 𝓘(ℝ, Fin d → ℝ) ∞ ψ ∧
        Function.LeftInverse ψ (QuotientGroup.malcevCoordInv X) ∧
        Function.RightInverse ψ (QuotientGroup.malcevCoordInv X) := by
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
  have : MetrizableSpace G := metrizableSpace_of_t3_secondCountable G
  let _ : MetricSpace G := metrizableSpaceMetric G
  let _ : BoundarylessManifold (𝓡 d) G := ContMDiffMul.boundarylessManifold
  let L := LeftInvariantDerivation (𝓡 d) G
  let _ : FiniteDimensional ℝ L :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let c := QuotientGroup.malcevStructConst X
  let reprL : L →L[ℝ] (Fin d → ℝ) := X.equivFun.toLinearMap.toContinuousLinearMap
  let ψ : G → (Fin d → ℝ) := fun g ↦ QuotientGroup.expToMalcev c (reprL (log g))
  obtain ⟨S, hS⟩ := expToMalcev_eq_add_mvPolynomial hstrict
  have hetm_smooth : ContDiff ℝ ∞ (QuotientGroup.expToMalcev (A := ℝ) c) := by
    rw [contDiff_pi]; intro r
    have hfun : (fun x : Fin d → ℝ ↦ QuotientGroup.expToMalcev c x r) =
        fun x ↦ x r + MvPolynomial.eval (QuotientGroup.truncFin r x) (S r) :=
      funext fun x ↦ hS x r
    rw [hfun]
    have htr : ContDiff ℝ ∞ (QuotientGroup.truncFin (A := ℝ) r) :=
      contDiff_pi.mpr fun a ↦ by
        by_cases ha : a.val < r.val
        · simpa [QuotientGroup.truncFin_apply_of_lt ha] using
            (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) a : ContDiff ℝ ∞ _)
        · simpa [QuotientGroup.truncFin_apply_of_le (not_lt.mp ha)] using contDiff_const
    exact (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) r).add
      ((contDiff_mvPolynomial_eval_pi (S r)).comp htr)
  refine ⟨ψ, hetm_smooth.contMDiff.comp (reprL.contDiff.contMDiff.comp hlog_smooth),
    fun t ↦ ?_, fun g ↦ ?_⟩
  · dsimp only [ψ]
    rw [QuotientGroup.lieExp_malcevToExp X hstrict, hleft]
    have hrepr : reprL (∑ r : Fin d, QuotientGroup.malcevToExp c t r • X r) =
        QuotientGroup.malcevToExp c t := by
      ext r; change X.repr (∑ s : Fin d, QuotientGroup.malcevToExp c t s • X s) r = _
      simp [map_sum, map_smul, X.repr_self, Finsupp.single_apply]
    rw [hrepr, QuotientGroup.expToMalcev_malcevToExp hstrict]
  · dsimp only [ψ]
    rw [QuotientGroup.lieExp_malcevToExp X hstrict, QuotientGroup.malcevToExp_expToMalcev hstrict]
    change lieExp (I := 𝓡 d) (∑ r : Fin d, X.repr (log g) r • X r) = g
    rw [X.sum_repr, hright]

/-! ### 2. Rationality of Structure Constants from Integer Second-Kind Lattices -/

/-- Rationality of `bchCoord`, `malcevToExp`, and line evaluations of `expToMalcev` whenever the
strictly upper-triangular structure constants lie in $\mathbb{Q}$. -/
theorem rational_bch_and_malcevToExp {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ a b r : Fin d, r ≤ max a b → c a b r = 0)
    (hrat : ∀ a b r : Fin d, ∃ q : ℚ, c a b r = (q : ℝ)) :
    (∀ (x y : Fin d → ℚ) (r : Fin d),
      ∃ q : ℚ, QuotientGroup.bchCoord c (fun i ↦ (x i : ℝ)) (fun i ↦ (y i : ℝ)) r = (q : ℝ)) ∧
    (∀ (t : Fin d → ℚ) (r : Fin d),
      ∃ q : ℚ, QuotientGroup.malcevToExp c (fun i ↦ (t i : ℝ)) r = (q : ℝ)) ∧
    (∀ (v : Fin d → ℚ) (r : Fin d),
      ∃ P : Polynomial ℚ, P.coeff 0 = 0 ∧
        ∀ s : ℝ, QuotientGroup.expToMalcev c (fun i ↦ s * (v i : ℝ)) r =
          (P.map (algebraMap ℚ ℝ)).eval s) := by
  let R1 := Polynomial.liftsRing (algebraMap ℚ ℝ)
  let R2 := Polynomial.liftsRing (Polynomial.mapRingHom (algebraMap ℚ ℝ))
  have h1C : ∀ q : ℚ, Polynomial.C (q : ℝ) ∈ R1 := fun q ↦
    (Polynomial.lifts_iff_liftsRing (algebraMap ℚ ℝ) _).mp (Polynomial.C_mem_lifts _ q)
  have h1X : (Polynomial.X : Polynomial ℝ) ∈ R1 :=
    (Polynomial.lifts_iff_liftsRing (algebraMap ℚ ℝ) _).mp (Polynomial.X_mem_lifts _)
  have h1_iff : ∀ {p : Polynomial ℝ},
      p ∈ R1 ↔ ∃ P : Polynomial ℚ, P.map (algebraMap ℚ ℝ) = p := fun {p} ↦
    (Polynomial.lifts_iff_liftsRing (algebraMap ℚ ℝ) p).symm.trans (Polynomial.mem_lifts p)
  have h2C : ∀ {p : Polynomial ℝ}, p ∈ R1 → Polynomial.C p ∈ R2 := fun {p} hp ↦
    (Polynomial.lifts_iff_liftsRing (Polynomial.mapRingHom (algebraMap ℚ ℝ)) _).mp
      (Polynomial.C'_mem_lifts hp)
  have h2_coeff : ∀ {F : Polynomial (Polynomial ℝ)} (k : ℕ), F ∈ R2 → F.coeff k ∈ R1 :=
    fun k hF ↦ ((Polynomial.lifts_iff_coeff_lifts _).mp
      ((Polynomial.lifts_iff_liftsRing (Polynomial.mapRingHom (algebraMap ℚ ℝ)) _).mpr hF)) k
  have h2_deriv : ∀ {F : Polynomial (Polynomial ℝ)}, F ∈ R2 → F.derivative ∈ R2 := by
    intro F hF; obtain ⟨G, hG⟩ := (Polynomial.mem_lifts F).mp
      ((Polynomial.lifts_iff_liftsRing (Polynomial.mapRingHom (algebraMap ℚ ℝ)) F).mpr hF)
    rw [← hG]; change (G.map (Polynomial.mapRingHom (algebraMap ℚ ℝ))).derivative ∈ R2
    rw [Polynomial.derivative_map]
    exact (Polynomial.lifts_iff_liftsRing (Polynomial.mapRingHom (algebraMap ℚ ℝ)) _).mp
      ((Polynomial.mem_lifts _).mpr ⟨G.derivative, rfl⟩)
  have h2_int : ∀ {F : Polynomial (Polynomial ℝ)}, F ∈ R2 → QuotientGroup.integratePoly F ∈ R2 := by
    intro F hF; rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts]; intro k
    cases k with
    | zero => rw [QuotientGroup.coeff_integratePoly_zero]; exact Subring.zero_mem R1
    | succ k =>
      rw [QuotientGroup.coeff_integratePoly_succ, ← Polynomial.C_eq_algebraMap,
        show (Polynomial.C (((k : ℝ) + 1)⁻¹)) = Polynomial.C ((((k : ℚ) + 1)⁻¹ : ℚ) : ℝ) by
          push_cast; rfl]
      exact Subring.mul_mem R1 (h1C _) (h2_coeff k hF)
  have h2_eval1 : ∀ {F : Polynomial (Polynomial ℝ)}, F ∈ R2 → F.eval 1 ∈ R1 := fun {F} hF ↦ by
    rw [Polynomial.eval_eq_sum_range]
    exact Subring.sum_mem R1 fun k _ ↦ by simpa using h2_coeff k hF
  have h2_bchAux : ∀ (x y : Fin d → Polynomial ℝ), (∀ i, x i ∈ R1) → (∀ i, y i ∈ R1) →
      ∀ (m : ℕ) (r : Fin d), QuotientGroup.bchPolyAux c x y m r ∈ R2 := by
    intro x y hx hy m; induction m with
    | zero => intro r; rw [QuotientGroup.bchPolyAux_zero]; exact Subring.zero_mem R2
    | succ m ih =>
      intro r; rw [QuotientGroup.bchPolyAux_succ]; split_ifs with hlt heq
      · exact ih r
      · have hI : ∀ k r', QuotientGroup.iterAdPoly c (QuotientGroup.bchPolyAux c x y m) k
            (fun j ↦ (QuotientGroup.bchPolyAux c x y m j).derivative) r' ∈ R2 := fun k ↦ by
          induction k with
          | zero => intro r'; exact h2_deriv (ih r')
          | succ k ihk =>
            intro r'; rw [QuotientGroup.iterAdPoly_succ, QuotientGroup.adPoly_def]
            refine Subring.sum_mem R2 fun i _ ↦ Subring.sum_mem R2 fun j _ ↦ ?_
            obtain ⟨cq, hcq⟩ := hrat i j r'
            have hC : Polynomial.C (algebraMap ℝ (Polynomial ℝ) (c i j r')) ∈ R2 := h2C (by
              rw [← Polynomial.C_eq_algebraMap, hcq]; exact h1C cq)
            exact Subring.mul_mem R2 (Subring.mul_mem R2 hC (ih i)) (ihk j)
        refine Subring.add_mem R2 (h2C (hx r)) (h2_int (Subring.sub_mem R2 (h2C (hy r))
          (Subring.sum_mem R2 fun k _ ↦ Subring.mul_mem R2 (h2C ?_) (hI k r))))
        rw [← Polynomial.C_eq_algebraMap, show (-1 : ℝ) ^ k / ((k + 1).factorial : ℝ) =
          ((((-1 : ℚ) ^ k / ((k + 1).factorial : ℚ) : ℚ)) : ℝ) by push_cast; rfl]
        exact h1C _
      · exact Subring.zero_mem R2
  have hbch_poly : ∀ (x y : Fin d → Polynomial ℝ), (∀ i, x i ∈ R1) → (∀ i, y i ∈ R1) →
      ∀ r : Fin d, QuotientGroup.bchCoord c x y r ∈ R1 :=
    fun x y hx hy r ↦ h2_eval1 (h2_bchAux x y hx hy d r)
  have hmte_poly : ∀ (t : Fin d → Polynomial ℝ), (∀ i, t i ∈ R1) →
      ∀ (m : ℕ) (r : Fin d), QuotientGroup.malcevToExpAux c t m r ∈ R1 := by
    intro t ht m; induction m with
    | zero => intro r; rw [QuotientGroup.malcevToExpAux_zero]; exact Subring.zero_mem R1
    | succ m ih =>
      intro r; rw [QuotientGroup.malcevToExpAux_succ]; split_ifs with hm
      · refine hbch_poly _ _ ih (fun j ↦ ?_) r
        by_cases hj : j = ⟨m, hm⟩
        · subst hj; simpa using ht ⟨m, hm⟩
        · simp [Pi.single_eq_of_ne hj]
      · exact ih r
  have hetm_poly : ∀ (x : Fin d → Polynomial ℝ), (∀ i, x i ∈ R1) →
      ∀ (m : ℕ) (r : Fin d), QuotientGroup.expToMalcevAux c x m r ∈ R1 := by
    intro x hx m; induction m with
    | zero => intro r; rw [QuotientGroup.expToMalcevAux_zero]; exact Subring.zero_mem R1
    | succ m ih =>
      intro r; rw [QuotientGroup.expToMalcevAux_succ]; split_ifs
      · exact ih r
      · exact Subring.sub_mem R1 (hx r) (hmte_poly _ ih m r)
      · exact Subring.zero_mem R1
  have hconst_rat : ∀ {p : Polynomial ℝ}, p ∈ R1 → ∃ q : ℚ, p.eval 0 = (q : ℝ) := fun {p} hp ↦ by
    obtain ⟨q, hq⟩ := ((Polynomial.lifts_iff_coeff_lifts _).mp
      ((Polynomial.lifts_iff_liftsRing (algebraMap ℚ ℝ) _).mpr hp)) 0
    exact ⟨q, by rw [← Polynomial.coeff_zero_eq_eval_zero, ← hq]; rfl⟩
  refine ⟨fun x y r ↦ ?_, fun t r ↦ ?_, fun v r ↦ ?_⟩
  · obtain ⟨q, hq⟩ := hconst_rat (hbch_poly (fun i ↦ Polynomial.C (x i : ℝ))
      (fun i ↦ Polynomial.C (y i : ℝ)) (fun i ↦ h1C (x i)) (fun i ↦ h1C (y i)) r)
    have hmap := QuotientGroup.map_bchCoord (Polynomial.aeval (0 : ℝ)) hstrict
      (fun i ↦ Polynomial.C (x i : ℝ)) (fun i ↦ Polynomial.C (y i : ℝ)) r
    rw [show (Polynomial.aeval (0 : ℝ) ∘ fun i ↦ Polynomial.C (x i : ℝ)) =
        fun i ↦ (x i : ℝ) from funext fun _ ↦ by simp,
      show (Polynomial.aeval (0 : ℝ) ∘ fun i ↦ Polynomial.C (y i : ℝ)) =
        fun i ↦ (y i : ℝ) from funext fun _ ↦ by simp] at hmap
    exact ⟨q, by simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
      hmap.symm.trans hq⟩
  · obtain ⟨q, hq⟩ := hconst_rat (hmte_poly (fun i ↦ Polynomial.C (t i : ℝ))
      (fun i ↦ h1C (t i)) d r)
    have hmap := QuotientGroup.map_malcevToExp (Polynomial.aeval (0 : ℝ)) hstrict
      (fun i ↦ Polynomial.C (t i : ℝ)) r
    rw [show (Polynomial.aeval (0 : ℝ) ∘ fun i ↦ Polynomial.C (t i : ℝ)) =
        fun i ↦ (t i : ℝ) from funext fun _ ↦ by simp] at hmap
    exact ⟨q, by simpa [QuotientGroup.malcevToExp_def, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map] using hmap.symm.trans hq⟩
  · let polyR := QuotientGroup.expToMalcev c (fun i : Fin d ↦ Polynomial.C (v i : ℝ) * Polynomial.X)
    obtain ⟨P, hP⟩ := h1_iff.mp (hetm_poly _ (fun i ↦ Subring.mul_mem R1 (h1C (v i)) h1X) d r)
    have heval_poly : ∀ s : ℝ,
        QuotientGroup.expToMalcev c (fun i ↦ s * (v i : ℝ)) r = (polyR r).eval s := fun s ↦ by
      let ev : Polynomial ℝ →ₐ[ℝ] ℝ := Polynomial.aeval s
      have hmap := QuotientGroup.map_expToMalcev ev hstrict
        (fun i : Fin d ↦ Polynomial.C (v i : ℝ) * Polynomial.X) r
      rw [show (ev ∘ fun i : Fin d ↦ Polynomial.C (v i : ℝ) * Polynomial.X) =
          fun i ↦ s * (v i : ℝ) from funext fun i ↦ by
        dsimp only [Function.comp_def, ev]
        rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_comm]; rfl] at hmap
      rw [← hmap]; exact Polynomial.coe_aeval_eq_eval s ▸ rfl
    refine ⟨P, Rat.cast_eq_zero (α := ℝ).mp ?_, fun s ↦ ?_⟩
    · change (algebraMap ℚ ℝ) (P.coeff 0) = 0
      rw [← Polynomial.coeff_map, hP, ← QuotientGroup.expToMalcev_def,
        Polynomial.coeff_zero_eq_eval_zero, ← heval_poly 0,
        show (fun i ↦ (0 : ℝ) * (v i : ℝ)) = 0 from funext fun _ ↦ zero_mul _,
        QuotientGroup.expToMalcev_zero hstrict, Pi.zero_apply]
    · rw [hP, ← QuotientGroup.expToMalcev_def]; exact heval_poly s

private lemma poly_lifts_rat_of_eval_nat :
    ∀ (k : ℕ) {P : Polynomial ℝ}, P.natDegree < k →
      (∀ m : ℕ, ∃ q : ℚ, P.eval (m : ℝ) = (q : ℝ)) →
      P ∈ Polynomial.liftsRing (algebraMap ℚ ℝ)
  | 0, _, h, _ => (Nat.not_lt_zero _ h).elim
  | k + 1, P, hdeg, heval => by
    let R1 := Polynomial.liftsRing (algebraMap ℚ ℝ)
    have h1_iff : ∀ {p : Polynomial ℝ},
        p ∈ R1 ↔ ∃ Q : Polynomial ℚ, Q.map (algebraMap ℚ ℝ) = p := fun {p} ↦
      (Polynomial.lifts_iff_liftsRing (algebraMap ℚ ℝ) p).symm.trans (Polynomial.mem_lifts p)
    obtain ⟨q₀, hq₀⟩ := heval 0; rw [Nat.cast_zero] at hq₀
    have hc0 : P.coeff 0 = (q₀ : ℝ) := by rw [Polynomial.coeff_zero_eq_eval_zero, hq₀]
    by_cases hd0 : P.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hc0]
      exact h1_iff.mpr ⟨Polynomial.C q₀, by simp⟩
    · have hdiv_lt : P.divX.natDegree < k := by
        have hpos : 0 < P.natDegree := Nat.pos_of_ne_zero hd0
        have h := Polynomial.natDegree_divX_eq_natDegree_tsub_one (p := P)
        omega
      let R₁ : Polynomial ℝ := P.divX.comp (Polynomial.X + 1)
      have hR₁_lt : R₁.natDegree < k := by
        refine lt_of_le_of_lt (Polynomial.natDegree_comp_le.trans ?_) hdiv_lt
        have h1 : (Polynomial.X + 1 : Polynomial ℝ).natDegree ≤ 1 := by
          rw [show (1 : Polynomial ℝ) = Polynomial.C 1 from rfl, Polynomial.natDegree_X_add_C]
        exact (Nat.mul_le_mul_left _ h1).trans (by simp)
      have hR₁_eval : ∀ m : ℕ, ∃ q : ℚ, R₁.eval (m : ℝ) = (q : ℝ) := fun m ↦ by
        obtain ⟨qm, hqm⟩ := heval (m + 1)
        have hm_pos : ((m : ℝ) + 1) ≠ 0 := by positivity
        have hm_eq := congrArg (Polynomial.eval ((m + 1 : ℕ) : ℝ)) (Polynomial.X_mul_divX_add P)
        rw [hqm] at hm_eq
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
          hc0, Nat.cast_add, Nat.cast_one] at hm_eq
        refine ⟨(qm - q₀) / ((m : ℚ) + 1), ?_⟩
        dsimp only [R₁]
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        push_cast; field_simp [hm_pos]; linarith
      obtain ⟨Q₁, hQ₁⟩ := h1_iff.mp (poly_lifts_rat_of_eval_nat k hR₁_lt hR₁_eval)
      refine h1_iff.mpr ⟨Polynomial.X * Q₁.comp (Polynomial.X - 1) + Polynomial.C q₀, ?_⟩
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
        Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, hQ₁]
      change Polynomial.X * (P.divX.comp (Polynomial.X + 1)).comp (Polynomial.X - 1) +
        Polynomial.C (q₀ : ℝ) = P
      rw [Polynomial.comp_assoc, show (Polynomial.X + 1 : Polynomial ℝ).comp (Polynomial.X - 1) =
        Polynomial.X by simp, Polynomial.comp_X, ← hc0, Polynomial.X_mul_divX_add]

private lemma bchPolyAux_zero_and_congr_of_vanish_le {d : ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (m₀ : ℕ)
    {x y : Fin d → ℝ} (hx : ∀ s : Fin d, s.val ≤ m₀ → x s = 0)
    (hy : ∀ s : Fin d, s.val ≤ m₀ → y s = 0) :
    let c' : Fin d → Fin d → Fin d → ℝ := fun i j r ↦ if m₀ < max i.val j.val then c i j r else 0
    ∀ m : ℕ, (∀ s : Fin d, s.val ≤ m₀ → QuotientGroup.bchPolyAux c x y m s = 0) ∧
      QuotientGroup.bchPolyAux c x y m = QuotientGroup.bchPolyAux c' x y m := by
  intro c' m; induction m with
  | zero => exact ⟨fun _ _ ↦ by simp [QuotientGroup.bchPolyAux_zero], rfl⟩
  | succ m ih =>
    obtain ⟨ih_zero, ih_eq⟩ := ih
    have had_eq : ∀ (W : Fin d → Polynomial ℝ) (r : Fin d),
        QuotientGroup.adPoly c (QuotientGroup.bchPolyAux c x y m) W r =
          QuotientGroup.adPoly c' (QuotientGroup.bchPolyAux c x y m) W r := fun W r ↦ by
      simp only [QuotientGroup.adPoly_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hgt : m₀ < max i.val j.val
      · simp only [c', hgt, ↓reduceIte]
      · have hi : i.val ≤ m₀ := (le_max_left i.val j.val).trans (not_lt.mp hgt)
        simp [ih_zero i hi]
    have hiter_eq : ∀ (k : ℕ), 1 ≤ k → ∀ r : Fin d,
        QuotientGroup.iterAdPoly c (QuotientGroup.bchPolyAux c x y m) k
          (fun j ↦ (QuotientGroup.bchPolyAux c x y m j).derivative) r =
        QuotientGroup.iterAdPoly c' (QuotientGroup.bchPolyAux c x y m) k
          (fun j ↦ (QuotientGroup.bchPolyAux c x y m j).derivative) r := by
      intro k hk; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
      induction n with
      | zero =>
        intro r; simpa [QuotientGroup.iterAdPoly_succ, QuotientGroup.iterAdPoly_zero] using
          had_eq _ r
      | succ n ihn =>
        intro r
        rw [QuotientGroup.iterAdPoly_succ, QuotientGroup.iterAdPoly_succ, had_eq]
        exact congrArg (fun W ↦ QuotientGroup.adPoly c' _ W r)
          (funext fun j ↦ ihn (Nat.succ_pos n) j)
    refine ⟨fun s hs ↦ ?_, funext fun r ↦ ?_⟩
    · rw [QuotientGroup.bchPolyAux_succ]
      split_ifs with hlt heq
      · exact ih_zero s hs
      · have hzero_all : QuotientGroup.bchPolyAux c x y m = 0 := funext fun j ↦ by
          by_cases hjm : j.val < m
          · exact ih_zero j (by omega)
          · have haux : ∀ n : ℕ, n ≤ j.val → QuotientGroup.bchPolyAux c x y n j = 0 := by
              intro n hn; induction n with
              | zero => simp [QuotientGroup.bchPolyAux_zero]
              | succ n _ =>
                rw [QuotientGroup.bchPolyAux_succ]
                have hlt_n : ¬ j.val < n := by omega
                have hne_n : j.val ≠ n := by omega
                simp [hlt_n, hne_n]
            exact haux m (not_lt.mp hjm)
        have hsum0 : (∑ k ∈ Finset.Ico 1 d,
            Polynomial.C (algebraMap ℝ ℝ ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ))) *
              QuotientGroup.iterAdPoly c (QuotientGroup.bchPolyAux c x y m) k
                (fun j ↦ (QuotientGroup.bchPolyAux c x y m j).derivative) s) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hk).1
          rw [QuotientGroup.iterAdPoly_succ, hzero_all]
          simp [QuotientGroup.adPoly_def]
        rw [hx s hs, hy s hs, hsum0]; simp
      · rfl
    · rw [QuotientGroup.bchPolyAux_succ, QuotientGroup.bchPolyAux_succ]
      split_ifs with hlt heq
      · exact congrFun ih_eq r
      · congr 2; refine congrArg (_ - ·) (Finset.sum_congr rfl fun k hk ↦ congrArg (_ * ·) ?_)
        rw [hiter_eq k (Finset.mem_Ico.mp hk).1 r, ih_eq]
      · rfl

private lemma malcevToExp_congr_of_vanish_le {d : ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (m₀ : ℕ)
    {u : Fin d → ℝ} (hu : ∀ s : Fin d, s.val ≤ m₀ → u s = 0) :
    QuotientGroup.malcevToExp c u =
      QuotientGroup.malcevToExp (fun i j r ↦ if m₀ < max i.val j.val then c i j r else 0) u := by
  let c' : Fin d → Fin d → Fin d → ℝ := fun i j r ↦ if m₀ < max i.val j.val then c i j r else 0
  suffices haux : ∀ n : ℕ,
      (∀ s : Fin d, s.val ≤ m₀ → QuotientGroup.malcevToExpAux c u n s = 0) ∧
        QuotientGroup.malcevToExpAux c u n = QuotientGroup.malcevToExpAux c' u n from
    (haux d).2
  intro n; induction n with
  | zero => exact ⟨fun _ _ ↦ by simp [QuotientGroup.malcevToExpAux_zero], rfl⟩
  | succ n ih =>
    obtain ⟨ih_zero, ih_eq⟩ := ih
    by_cases hn : n < d
    · have hsingle_zero : ∀ s : Fin d, s.val ≤ m₀ →
          Pi.single (M := fun _ : Fin d ↦ ℝ) ⟨n, hn⟩ (u ⟨n, hn⟩) s = 0 := fun s hs ↦ by
        by_cases hsn : s = ⟨n, hn⟩
        · subst hsn; simp [hu ⟨n, hn⟩ hs]
        · simp [Pi.single_eq_of_ne hsn]
      have hbch := bchPolyAux_zero_and_congr_of_vanish_le (c := c) m₀ ih_zero hsingle_zero
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · simp only [QuotientGroup.malcevToExpAux_succ, hn, ↓reduceDIte, QuotientGroup.bchCoord_def,
          QuotientGroup.bchPoly_eq_bchPolyAux]
        rw [(hbch (s.val + 1)).1 s hs, Polynomial.eval_zero]
      · simp only [QuotientGroup.malcevToExpAux_succ, hn, ↓reduceDIte]
        ext r; simp only [QuotientGroup.bchCoord_def, QuotientGroup.bchPoly_eq_bchPolyAux]
        rw [← ih_eq, (hbch (r.val + 1)).2]
    · simp only [QuotientGroup.malcevToExpAux_succ, hn, ↓reduceDIte]
      exact ⟨ih_zero, ih_eq⟩

private lemma lieExp_basis_mem_of_eq {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [T2Space G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {N : Subgroup G} {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hN_eq : (N : Set G) =
      QuotientGroup.malcevCoordInv X '' Set.range (fun k : Fin d → ℤ ↦ fun r ↦ (k r : ℝ)))
    (r : Fin d) : lieExp (I := 𝓡 d) (X r) ∈ N := by
  classical
  rw [← SetLike.mem_coe, hN_eq]
  refine ⟨Pi.single r (1 : ℝ), ⟨Pi.single r (1 : ℤ), ?_⟩, ?_⟩
  · ext i; by_cases h : i = r <;> simp [h]
  · rw [QuotientGroup.malcevCoordInv_single, one_smul]

/-- **Rationality of Structure Constants of an Integer Second-Kind Lattice**: if $\mathcal{X}$ has
strictly upper-triangular structure constants, `lieExp` is injective, and a subgroup $N \le G$
satisfies $N = \psi_{\mathcal{X}}^{-1}(\mathbb{Z}^d)$, then $c_{a,b}^r \in \mathbb{Q}$ for all
$a, b, r$. -/
theorem rational_malcevStructConst_of_intLattice {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hstrict : ∀ a b r : Fin d, r ≤ max a b → QuotientGroup.malcevStructConst X a b r = 0)
    (hinj : Function.Injective (lieExp (I := 𝓡 d) (G := G)))
    {N : Subgroup G}
    (hN_eq : (N : Set G) =
      QuotientGroup.malcevCoordInv X '' Set.range (fun k : Fin d → ℤ ↦ fun r ↦ (k r : ℝ))) :
    ∀ a b r : Fin d, ∃ q : ℚ, QuotientGroup.malcevStructConst X a b r = (q : ℝ) := by
  classical
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
  have : MetrizableSpace G := metrizableSpace_of_t3_secondCountable G
  let _ : MetricSpace G := metrizableSpaceMetric G
  let c := QuotientGroup.malcevStructConst X
  have hbch_neg : ∀ w : Fin d → ℝ, QuotientGroup.bchCoord c w (-w) = 0 := fun w ↦ by
    have heq : lieExp (I := 𝓡 d) (∑ r : Fin d, QuotientGroup.bchCoord c w (-w) r • X r) =
        lieExp (I := 𝓡 d) 0 := by
      rw [QuotientGroup.lieExp_bchCoord X hstrict]
      have hneg : ∑ r : Fin d, (-w) r • X r = -(∑ r : Fin d, w r • X r) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by simp
      rw [hneg, lieExp_neg, mul_inv_cancel, lieExp_zero]
    have h0 := hinj heq
    ext r; simpa [map_sum, map_smul, X.repr_self, Finsupp.single_apply] using
      congrArg (fun v ↦ X.repr v r) h0
  suffices hK : ∀ (K : ℕ) (a b r : Fin d), d - max a.val b.val ≤ K → ∃ q : ℚ, c a b r = (q : ℝ) from
    fun a b r ↦ hK d a b r (Nat.sub_le _ _)
  intro K; induction K with
  | zero =>
    intro a b _ hle; have := max_lt a.isLt b.isLt; omega
  | succ K ih =>
    have h_le : ∀ (a b r₀ : Fin d), a.val ≤ b.val → d - b.val ≤ K + 1 →
        ∃ q : ℚ, c a b r₀ = (q : ℝ) := by
      intro a b r₀ hab hK
      by_cases hr₀ : r₀.val ≤ b.val
      · refine ⟨0, ?_⟩
        rw [Rat.cast_zero]
        exact hstrict a b r₀ (le_trans (Fin.le_def.mpr hr₀) (le_max_right a b))
      · let m₀ : ℕ := b.val
        let c' : Fin d → Fin d → Fin d → ℝ :=
          fun i j r ↦ if m₀ < max i.val j.val then c i j r else 0
        have hstrict' : ∀ i j r : Fin d, r ≤ max i j → c' i j r = 0 := fun i j r hr ↦ by
          dsimp only [c']; split_ifs with hgt
          · exact hstrict i j r hr
          · rfl
        have hrat' : ∀ i j r : Fin d, ∃ q : ℚ, c' i j r = (q : ℝ) := fun i j r ↦ by
          dsimp only [c']; split_ifs with hgt
          · exact ih i j r (by have := max_lt i.isLt j.isLt; omega)
          · exact ⟨0, by simp⟩
        obtain ⟨-, hmte', -⟩ := rational_bch_and_malcevToExp hstrict' hrat'
        let ei : Fin d → Polynomial ℝ :=
          Pi.single (M := fun _ : Fin d ↦ Polynomial ℝ) a Polynomial.X
        let ej : Fin d → Polynomial ℝ :=
          Pi.single (M := fun _ : Fin d ↦ Polynomial ℝ) b Polynomial.X
        let commP := QuotientGroup.bchCoord c (QuotientGroup.bchCoord c ei ej)
          (QuotientGroup.bchCoord c (-ei) (-ej))
        have hev_commP : ∀ (t : ℝ) (s : Fin d),
            (commP s).eval t = QuotientGroup.bchCoord c
              (QuotientGroup.bchCoord c (Pi.single a t) (Pi.single b t))
              (QuotientGroup.bchCoord c (-(Pi.single a t)) (-(Pi.single b t))) s := by
          intro t s
          have haeval : ∀ p : Polynomial ℝ, Polynomial.aeval t p = p.eval t := fun p ↦ by
            rw [Polynomial.aeval_def, Algebra.algebraMap_self]; rfl
          have hev_bch : ∀ (U V : Fin d → Polynomial ℝ) (r : Fin d),
              (QuotientGroup.bchCoord c U V r).eval t =
                QuotientGroup.bchCoord c (fun i ↦ (U i).eval t) (fun j ↦ (V j).eval t) r :=
            fun U V r ↦ by
              simpa [Function.comp_def, haeval] using
                QuotientGroup.map_bchCoord (Polynomial.aeval t) hstrict U V r
          have hei_t : (fun i ↦ (ei i).eval t) = Pi.single (M := fun _ : Fin d ↦ ℝ) a t :=
            funext fun i ↦ by by_cases h : i = a <;> simp [ei, h]
          have hej_t : (fun i ↦ (ej i).eval t) = Pi.single (M := fun _ : Fin d ↦ ℝ) b t :=
            funext fun i ↦ by by_cases h : i = b <;> simp [ej, h]
          have hnei_t : (fun i ↦ ((-ei) i).eval t) = -(Pi.single (M := fun _ : Fin d ↦ ℝ) a t) :=
            funext fun i ↦ by by_cases h : i = a <;> simp [ei, h]
          have hnej_t : (fun i ↦ ((-ej) i).eval t) = -(Pi.single (M := fun _ : Fin d ↦ ℝ) b t) :=
            funext fun i ↦ by by_cases h : i = b <;> simp [ej, h]
          simp_rw [commP, hev_bch, hei_t, hej_t, hnei_t, hnej_t]
        have hcomm_group : ∀ t : ℝ,
            lieExp (I := 𝓡 d) (t • X a) * lieExp (I := 𝓡 d) (t • X b) *
                (lieExp (I := 𝓡 d) (t • X a))⁻¹ * (lieExp (I := 𝓡 d) (t • X b))⁻¹ =
              lieExp (I := 𝓡 d) (∑ r : Fin d, (commP r).eval t • X r) := fun t ↦ by
          have hsingle : ∀ (i : Fin d) (u : ℝ),
              ∑ r : Fin d, Pi.single (M := fun _ : Fin d ↦ ℝ) i u r • X r = u • X i := fun i u ↦ by
            rw [Finset.sum_eq_single i]
            · simp
            · intro r _ hr; simp [Pi.single_eq_of_ne hr]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hneg_single : ∀ (i : Fin d) (u : ℝ),
              (-(Pi.single (M := fun _ : Fin d ↦ ℝ) i u)) = Pi.single i (-u) :=
            fun i u ↦ funext fun r ↦ by by_cases h : r = i <;> simp [h]
          simp_rw [hev_commP t]
          rw [QuotientGroup.lieExp_bchCoord X hstrict, QuotientGroup.lieExp_bchCoord X hstrict,
            QuotientGroup.lieExp_bchCoord X hstrict, hneg_single, hneg_single,
            hsingle a t, hsingle b t, hsingle a (-t), hsingle b (-t),
            neg_smul, neg_smul, lieExp_neg, lieExp_neg, mul_assoc]
        have hcomm_vanish : ∀ (t : ℝ) (s : Fin d), s.val ≤ m₀ → (commP s).eval t = 0 := by
          intro t s hs
          rw [hev_commP t]
          set ea : Fin d → ℝ := Pi.single a t
          set eb : Fin d → ℝ := Pi.single b t
          have heb_lt : ∀ i : Fin d, i.val < b.val → eb i = 0 := fun i hi ↦ by
            by_cases h : i = b
            · simp [h] at hi
            · simp [eb, h]
          have hneb_lt : ∀ i : Fin d, i.val < b.val → (-eb) i = 0 :=
              fun i hi ↦ by simp [heb_lt i hi]
          set u₁ := QuotientGroup.bchCoord c ea eb
          set v₁ := QuotientGroup.bchCoord c (-ea) (-eb)
          have hu₁_lt : ∀ i : Fin d, i.val < b.val → u₁ i = ea i := fun i hi ↦
            QuotientGroup.bchCoord_eq_left_of_y_zero_lt hstrict heb_lt hi
          have hv₁_lt : ∀ i : Fin d, i.val < b.val → v₁ i = (-ea) i := fun i hi ↦
            QuotientGroup.bchCoord_eq_left_of_y_zero_lt hstrict hneb_lt hi
          rcases lt_or_eq_of_le hs with hslt | hseq
          · rw [QuotientGroup.bchCoord_congr_le hstrict (x₂ := ea) (y₂ := -ea)
              fun i hi ↦ ⟨hu₁_lt i (lt_of_le_of_lt hi hslt), hv₁_lt i (lt_of_le_of_lt hi hslt)⟩,
              hbch_neg ea]; rfl
          · have hu₁_b : u₁ b = ea b + eb b :=
              QuotientGroup.bchCoord_eq_add_of_y_zero_lt hstrict heb_lt
            have hv₁_b : v₁ b = (-ea) b + (-eb) b :=
              QuotientGroup.bchCoord_eq_add_of_y_zero_lt hstrict hneb_lt
            rw [Fin.ext hseq, QuotientGroup.bchCoord_eq_add_rem hstrict u₁ v₁ b, hu₁_b, hv₁_b]
            have htr_u : QuotientGroup.truncFin b u₁ = QuotientGroup.truncFin b ea :=
              funext fun i ↦ by
                by_cases hi : i.val < b.val
                · simp [QuotientGroup.truncFin_apply_of_lt hi, hu₁_lt i hi]
                · simp [QuotientGroup.truncFin_apply_of_le (not_lt.mp hi)]
            have htr_v : QuotientGroup.truncFin b v₁ = -(QuotientGroup.truncFin b ea) :=
              funext fun i ↦ by
                by_cases hi : i.val < b.val
                · simp [QuotientGroup.truncFin_apply_of_lt hi, hv₁_lt i hi]
                · simp [QuotientGroup.truncFin_apply_of_le (not_lt.mp hi)]
            rw [htr_u, htr_v, hbch_neg, Pi.zero_apply]; simp only [Pi.neg_apply]; ring
        have heval_rat : ∀ m : ℕ, ∃ q : ℚ, (commP r₀).eval (m : ℝ) = (q : ℝ) := fun m ↦ by
          have hga : lieExp (I := 𝓡 d) ((m : ℝ) • X a) ∈ N := by
            rw [Nat.cast_smul_eq_nsmul, lieExp_nsmul]
            exact pow_mem (lieExp_basis_mem_of_eq hN_eq a) m
          have hgb : lieExp (I := 𝓡 d) ((m : ℝ) • X b) ∈ N := by
            rw [Nat.cast_smul_eq_nsmul, lieExp_nsmul]
            exact pow_mem (lieExp_basis_mem_of_eq hN_eq b) m
          have hgm : lieExp (I := 𝓡 d) (∑ r : Fin d, (commP r).eval (m : ℝ) • X r) ∈
              (N : Set G) := by
            rw [← hcomm_group (m : ℝ), SetLike.mem_coe]
            exact mul_mem (mul_mem (mul_mem hga hgb) (inv_mem hga)) (inv_mem hgb)
          rw [hN_eq] at hgm
          obtain ⟨_, ⟨k, rfl⟩, hk_eq⟩ := hgm
          have hcoord_eq : (fun r ↦ (commP r).eval (m : ℝ)) =
              QuotientGroup.malcevToExp c (fun i ↦ (k i : ℝ)) := by
            rw [QuotientGroup.lieExp_malcevToExp X hstrict] at hk_eq
            have hv := hinj hk_eq.symm
            ext r; simpa [map_sum, map_smul, X.repr_self, Finsupp.single_apply] using
              congrArg (fun v ↦ X.repr v r) hv
          have hk_etm : (fun i ↦ (k i : ℝ)) =
              QuotientGroup.expToMalcev c (fun r ↦ (commP r).eval (m : ℝ)) := by
            rw [hcoord_eq, QuotientGroup.expToMalcev_malcevToExp hstrict]
          have hk_vanish : ∀ s : Fin d, s.val ≤ m₀ → (k s : ℝ) = 0 := fun s hs ↦ by
            have h := congrFun hk_etm s; rw [h]
            rw [QuotientGroup.expToMalcev_congr_le c (x₂ := 0) fun i hi ↦
              hcomm_vanish (m : ℝ) i (hi.trans hs), QuotientGroup.expToMalcev_zero hstrict]; rfl
          have hmte_eq := malcevToExp_congr_of_vanish_le (c := c) m₀ hk_vanish
          rw [congrFun hcoord_eq r₀, hmte_eq]
          exact hmte' (fun i ↦ (k i : ℚ)) r₀
        have hmem_R1 := poly_lifts_rat_of_eval_nat ((commP r₀).natDegree + 1)
          (Nat.lt_succ_self _) heval_rat
        obtain ⟨Q, hQ⟩ := (Polynomial.mem_lifts (commP r₀)).mp
          ((Polynomial.lifts_iff_liftsRing (algebraMap ℚ ℝ) _).mpr hmem_R1)
        refine ⟨Q.coeff 2, ?_⟩
        change QuotientGroup.malcevStructConst X a b r₀ = (Q.coeff 2 : ℝ)
        rw [← QuotientGroup.bchCoord_comm_coeff_two hstrict (QuotientGroup.malcevStructConst_skew X)
          a b r₀, show (QuotientGroup.bchCoord c _ _ r₀) = commP r₀ from rfl, ← hQ,
          Polynomial.coeff_map]; rfl
    intro a b r₀ hK
    rcases le_total a.val b.val with hab | hba
    · exact h_le a b r₀ hab (by rwa [max_eq_right hab] at hK)
    · obtain ⟨q, hq⟩ := h_le b a r₀ hba (by rwa [max_eq_left hba] at hK)
      refine ⟨-q, ?_⟩
      change QuotientGroup.malcevStructConst X a b r₀ = ((-q : ℚ) : ℝ)
      rw [QuotientGroup.malcevStructConst_skew X a b r₀]; change -c b a r₀ = _; rw [hq]
      push_cast; rfl

/-! ### 3. Polynomial Smooth Homomorphism Extension and Uniqueness -/

private lemma mvPolynomial_eq_zero_of_eval_int_eq_zero_real :
    ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℝ),
      (∀ x : Fin n → ℤ, MvPolynomial.eval (fun i ↦ (x i : ℝ)) p = 0) → p = 0 := by
  intro n; induction n with
  | zero =>
    intro p hp
    have h0 : p = MvPolynomial.C (p.coeff 0) := by
      ext m; rw [Subsingleton.elim m 0, MvPolynomial.coeff_C, ite_eq_left rfl]
    have hp0 := hp Fin.elim0
    rw [h0, (show (fun i : Fin 0 ↦ ((Fin.elim0 i : ℤ) : ℝ)) = 0 from Subsingleton.elim _ _),
      MvPolynomial.eval_C] at hp0
    rw [h0, hp0, map_zero]
  | succ n ih =>
    intro p hp; apply (MvPolynomial.finSuccEquiv ℝ n).injective; rw [map_zero]
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem
      (fun a b h ↦ Int.cast_injective (MvPolynomial.C_injective (Fin n) ℝ h)) fun z ↦ ?_)
    change Polynomial.IsRoot ((MvPolynomial.finSuccEquiv ℝ n) p) (MvPolynomial.C (z : ℝ))
    rw [Polynomial.IsRoot.def]; refine ih _ fun s ↦ ?_
    let φ : MvPolynomial (Fin n) ℝ →+* ℝ := MvPolynomial.eval (fun i ↦ (s i : ℝ))
    have hhom := Polynomial.hom_eval₂ ((MvPolynomial.finSuccEquiv ℝ n) p)
      (RingHom.id _) φ (MvPolynomial.C (z : ℝ))
    rw [Polynomial.eval₂_id, RingHom.comp_id, ← Polynomial.eval_map] at hhom; rw [hhom]
    change Polynomial.eval (MvPolynomial.eval (fun i ↦ (s i : ℝ)) (MvPolynomial.C (z : ℝ)))
      (Polynomial.map _ ((MvPolynomial.finSuccEquiv ℝ n) p)) = 0
    rw [MvPolynomial.eval_C, ← MvPolynomial.eval_eq_eval_mv_eval']
    have hcons : Fin.cons (z : ℝ) (fun i : Fin n ↦ (s i : ℝ)) =
        fun i : Fin (n + 1) ↦ ((Fin.cons (α := fun _ ↦ ℤ) z s i : ℤ) : ℝ) := by
      ext i; induction i using Fin.cases <;> simp
    rw [hcons]; exact hp (Fin.cons z s)

private lemma mvPolynomial_eval_eq_of_int_real {σ : Type*} [Finite σ]
    {p q : MvPolynomial σ ℝ}
    (h : ∀ x : σ → ℤ,
      MvPolynomial.eval (fun s ↦ (x s : ℝ)) p = MvPolynomial.eval (fun s ↦ (x s : ℝ)) q)
    (v : σ → ℝ) :
    MvPolynomial.eval v p = MvPolynomial.eval v q := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  have hpq : p = q := sub_eq_zero.mp <| (MvPolynomial.renameEquiv ℝ e).injective <| by
    rw [map_zero]
    refine mvPolynomial_eq_zero_of_eval_int_eq_zero_real (Fintype.card σ) _ fun y ↦ ?_
    change MvPolynomial.eval (fun i ↦ (y i : ℝ)) (MvPolynomial.rename e (p - q)) = 0
    rw [map_sub, map_sub, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
    simpa [Function.comp_def] using sub_eq_zero.mpr (h (fun s ↦ y (e s)))
  rw [hpq]

private noncomputable def bchProdAcc {d₁ d₂ : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]
    (c₂ : Fin d₂ → Fin d₂ → Fin d₂ → ℝ) (yMat : Fin d₁ → Fin d₂ → ℝ)
    (u : Fin d₁ → A) : ℕ → (Fin d₂ → A)
  | 0 => 0
  | m + 1 =>
    if h : m < d₁ then
      QuotientGroup.bchCoord c₂ (bchProdAcc c₂ yMat u m)
        (fun j ↦ u ⟨m, h⟩ * algebraMap ℝ A (yMat ⟨m, h⟩ j))
    else bchProdAcc c₂ yMat u m

private lemma map_bchProdAcc {d₁ d₂ : ℕ} {A B : Type*} [CommRing A] [Algebra ℝ A]
    [CommRing B] [Algebra ℝ B] (ev : A →ₐ[ℝ] B)
    {c₂ : Fin d₂ → Fin d₂ → Fin d₂ → ℝ}
    (hstrict₂ : ∀ a b r : Fin d₂, r ≤ max a b → c₂ a b r = 0)
    (yMat : Fin d₁ → Fin d₂ → ℝ) (u : Fin d₁ → A) :
    ∀ m : ℕ, ev ∘ bchProdAcc c₂ yMat u m = bchProdAcc c₂ yMat (ev ∘ u) m
  | 0 => funext fun _ ↦ by simp [bchProdAcc]
  | m + 1 => by
    have ih := map_bchProdAcc ev hstrict₂ yMat u m
    ext j; dsimp only [Function.comp_apply, bchProdAcc]
    split_ifs with h
    · rw [QuotientGroup.map_bchCoord ev hstrict₂, ih]
      congr 1; ext s; simp [Function.comp_apply, AlgHom.commutes]
    · exact congrFun ih j

/-- **Coordinate Mal'cev Homomorphism Extension & Uniqueness**: any homomorphism
$\varphi \colon N_1 \to G_2$ from an integer second-kind lattice $N_1 \le G_1$ extends to a smooth
Lie-group homomorphism $G_1 \to G_2$, unique among all continuous group homomorphisms extending
$\varphi$. -/
theorem existsUnique_hom_extension_of_malcevCoord {d₁ d₂ : ℕ} {G₁ G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [T2Space G₁] [SecondCountableTopology G₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin d₁)) G₁] [LieGroup (𝓡 d₁) ∞ G₁]
    [Group G₂] [TopologicalSpace G₂] [T2Space G₂] [SecondCountableTopology G₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin d₂)) G₂] [LieGroup (𝓡 d₂) ∞ G₂]
    {X₁ : Module.Basis (Fin d₁) ℝ (LeftInvariantDerivation (𝓡 d₁) G₁)}
    (hstrict₁ : ∀ a b r : Fin d₁, r ≤ max a b → QuotientGroup.malcevStructConst X₁ a b r = 0)
    {ψ₁ : G₁ → (Fin d₁ → ℝ)}
    (hψ₁_smooth : ContMDiff (𝓡 d₁) 𝓘(ℝ, Fin d₁ → ℝ) ∞ ψ₁)
    (hψ₁_left : Function.LeftInverse ψ₁ (QuotientGroup.malcevCoordInv X₁))
    (hψ₁_right : Function.RightInverse ψ₁ (QuotientGroup.malcevCoordInv X₁))
    {N₁ : Subgroup G₁}
    (hN₁_eq : (N₁ : Set G₁) =
      QuotientGroup.malcevCoordInv X₁ '' Set.range (fun k : Fin d₁ → ℤ ↦ fun r ↦ (k r : ℝ)))
    {X₂ : Module.Basis (Fin d₂) ℝ (LeftInvariantDerivation (𝓡 d₂) G₂)}
    (hstrict₂ : ∀ a b r : Fin d₂, r ≤ max a b → QuotientGroup.malcevStructConst X₂ a b r = 0)
    {log₂ : G₂ → LeftInvariantDerivation (𝓡 d₂) G₂}
    (hleft₂ : Function.LeftInverse log₂ (lieExp (I := 𝓡 d₂) (G := G₂)))
    (hright₂ : Function.RightInverse log₂ (lieExp (I := 𝓡 d₂) (G := G₂)))
    (φ : N₁ →* G₂) :
    ∃ Φ : G₁ →* G₂, (ContMDiff (𝓡 d₁) (𝓡 d₂) ∞ Φ ∧ ∀ x : N₁, Φ x.val = φ x) ∧
      ∀ Ψ : G₁ →* G₂, Continuous Ψ → (∀ x : N₁, Ψ x.val = φ x) → Ψ = Φ := by
  classical
  have : LocallyCompactSpace G₁ := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d₁)) G₁
  have : LocallyCompactSpace G₂ := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d₂)) G₂
  have : MetrizableSpace G₁ := metrizableSpace_of_t3_secondCountable G₁
  have : MetrizableSpace G₂ := metrizableSpace_of_t3_secondCountable G₂
  let _ : MetricSpace G₁ := metrizableSpaceMetric G₁
  let _ : MetricSpace G₂ := metrizableSpaceMetric G₂
  let _ : BoundarylessManifold (𝓡 d₂) G₂ := ContMDiffMul.boundarylessManifold
  let L₂ := LeftInvariantDerivation (𝓡 d₂) G₂
  let _ : FiniteDimensional ℝ L₂ :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let gen₁ : Fin d₁ → N₁ := fun r ↦ ⟨lieExp (I := 𝓡 d₁) (X₁ r), lieExp_basis_mem_of_eq hN₁_eq r⟩
  let Y : Fin d₁ → L₂ := fun r ↦ log₂ (φ (gen₁ r))
  let yMat : Fin d₁ → Fin d₂ → ℝ := fun r j ↦ X₂.repr (Y r) j
  let c₁ := QuotientGroup.malcevStructConst X₁
  let c₂ := QuotientGroup.malcevStructConst X₂
  let coordMap : (Fin d₁ → ℝ) → G₂ :=
    fun t ↦ (List.ofFn fun r : Fin d₁ ↦ lieExp (I := 𝓡 d₂) (t r • Y r)).prod
  let Φ_fun : G₁ → G₂ := fun g ↦ coordMap (ψ₁ g)
  have hcoord_bch : ∀ u : Fin d₁ → ℝ,
      coordMap u = lieExp (I := 𝓡 d₂) (∑ j : Fin d₂, bchProdAcc c₂ yMat u d₁ j • X₂ j) := by
    intro u
    let f : Fin d₁ → G₂ := fun r ↦ lieExp (I := 𝓡 d₂) (u r • Y r)
    have haux : ∀ m : ℕ, m ≤ d₁ →
        ((List.ofFn f).take m).prod =
          lieExp (I := 𝓡 d₂) (∑ j : Fin d₂, bchProdAcc c₂ yMat u m j • X₂ j) := by
      intro m hm; induction m with
      | zero => simp [bchProdAcc]
      | succ m ih =>
        have hlt : m < d₁ := Nat.lt_of_succ_le hm
        have hf_eq : f ⟨m, hlt⟩ =
            lieExp (I := 𝓡 d₂) (∑ j : Fin d₂, (u ⟨m, hlt⟩ * yMat ⟨m, hlt⟩ j) • X₂ j) := by
          dsimp only [f]
          conv_lhs => rw [← X₂.sum_repr (Y ⟨m, hlt⟩), Finset.smul_sum]
          exact congrArg (lieExp (I := 𝓡 d₂)) (Finset.sum_congr rfl fun j _ ↦ by
            rw [smul_smul])
        rw [List.take_succ_eq_append_getElem (by simp [hlt]), List.getElem_ofFn,
          List.prod_append, List.prod_singleton, ih (Nat.le_of_succ_le hm), hf_eq]
        simp only [bchProdAcc, hlt, ↓reduceDIte, Algebra.algebraMap_self, RingHom.id_apply]
        rw [QuotientGroup.lieExp_bchCoord X₂ hstrict₂]
    have hfull := haux d₁ le_rfl
    rw [List.take_of_length_le (by simp)] at hfull
    exact hfull
  have hΦ_ext : ∀ x : N₁, Φ_fun x.val = φ x := fun x ↦ by
    have hx_set : x.val ∈ (N₁ : Set G₁) := x.property; rw [hN₁_eq] at hx_set
    obtain ⟨_, ⟨k, rfl⟩, hkx⟩ := hx_set
    have hψk : ψ₁ x.val = fun r ↦ (k r : ℝ) := by rw [← hkx, hψ₁_left]
    have hterm₁ : ∀ r : Fin d₁,
        lieExp (I := 𝓡 d₁) ((k r : ℝ) • X₁ r) = ((gen₁ r ^ k r : N₁) : G₁) := fun r ↦ by
      induction k r using Int.induction_on with
      | zero => simp
      | succ _ ihm =>
        rw [Int.cast_add, Int.cast_one, lieExp_add_smul, one_smul, ihm, zpow_add_one]; rfl
      | pred _ ihm =>
        rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg, lieExp_add_smul, ihm, zpow_sub_one,
          neg_one_smul, lieExp_neg]; rfl
    have hterm₂ : ∀ r : Fin d₁,
        lieExp (I := 𝓡 d₂) ((k r : ℝ) • Y r) = φ (gen₁ r) ^ k r := fun r ↦ by
      have hYr : lieExp (I := 𝓡 d₂) (Y r) = φ (gen₁ r) := hright₂ _
      induction k r using Int.induction_on with
      | zero => simp
      | succ _ ihm =>
        rw [Int.cast_add, Int.cast_one, lieExp_add_smul, one_smul, ihm, hYr, zpow_add_one]
      | pred _ ihm =>
        rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg, lieExp_add_smul, ihm,
          neg_one_smul, lieExp_neg, hYr, zpow_sub_one]
    have hx_prod : x = (List.ofFn fun r : Fin d₁ ↦ gen₁ r ^ k r).prod := by
      apply Subtype.ext; change x.val = N₁.subtype _
      rw [← hkx, map_list_prod N₁.subtype, List.map_ofFn, QuotientGroup.malcevCoordInv_def]
      congr 1; exact List.ext_get (by simp) fun i hi₁ hi₂ ↦ by
        have hi : i < d₁ := by simpa using hi₁
        simp only [List.get_eq_getElem, List.getElem_ofFn, Function.comp_apply,
          Subgroup.coe_subtype]
        exact hterm₁ ⟨i, hi⟩
    dsimp only [Φ_fun, coordMap]; rw [hψk, hx_prod, map_list_prod φ, List.map_ofFn]
    congr 1; exact List.ext_get (by simp) fun i hi₁ hi₂ ↦ by
      have hi : i < d₁ := by simpa using hi₁
      simp only [List.get_eq_getElem, List.getElem_ofFn, Function.comp_apply, map_zpow]
      exact hterm₂ ⟨i, hi⟩
  have hΦ_one : Φ_fun 1 = 1 := by
    simpa only [Subgroup.coe_one, map_one] using hΦ_ext 1
  have hΦ_mul : ∀ g h : G₁, Φ_fun (g * h) = Φ_fun g * Φ_fun h := by
    let ι₁ : Fin d₁ → MvPolynomial (Fin d₁ ⊕ Fin d₁) ℝ := fun a ↦ MvPolynomial.X (Sum.inl a)
    let ι₂ : Fin d₁ → MvPolynomial (Fin d₁ ⊕ Fin d₁) ℝ := fun a ↦ MvPolynomial.X (Sum.inr a)
    let P_L : Fin d₂ → MvPolynomial (Fin d₁ ⊕ Fin d₁) ℝ :=
      bchProdAcc c₂ yMat (QuotientGroup.malcevMul c₁ ι₁ ι₂) d₁
    let P_R : Fin d₂ → MvPolynomial (Fin d₁ ⊕ Fin d₁) ℝ :=
      QuotientGroup.bchCoord c₂ (bchProdAcc c₂ yMat ι₁ d₁) (bchProdAcc c₂ yMat ι₂ d₁)
    have hev_LR : ∀ (t s : Fin d₁ → ℝ) (j : Fin d₂),
        MvPolynomial.eval (Sum.elim t s) (P_L j) =
          bchProdAcc c₂ yMat (QuotientGroup.malcevMul c₁ t s) d₁ j ∧
        MvPolynomial.eval (Sum.elim t s) (P_R j) =
          QuotientGroup.bchCoord c₂ (bchProdAcc c₂ yMat t d₁) (bchProdAcc c₂ yMat s d₁) j := by
      intro t s j
      let ev : MvPolynomial (Fin d₁ ⊕ Fin d₁) ℝ →ₐ[ℝ] ℝ :=
        { toRingHom := MvPolynomial.eval (Sum.elim t s), commutes' := fun _ ↦ by simp }
      have hι₁ : ev ∘ ι₁ = t := funext fun a ↦ by simp [ev, ι₁]
      have hι₂ : ev ∘ ι₂ = s := funext fun a ↦ by simp [ev, ι₂]
      have hm : ev ∘ QuotientGroup.malcevMul c₁ ι₁ ι₂ = QuotientGroup.malcevMul c₁ t s := by
        ext a; simpa [hι₁, hι₂] using QuotientGroup.map_malcevMul ev hstrict₁ ι₁ ι₂ a
      have hL := congrFun (map_bchProdAcc ev hstrict₂ yMat (QuotientGroup.malcevMul c₁ ι₁ ι₂) d₁) j
      rw [hm] at hL
      have hR := QuotientGroup.map_bchCoord ev hstrict₂
        (bchProdAcc c₂ yMat ι₁ d₁) (bchProdAcc c₂ yMat ι₂ d₁) j
      rw [map_bchProdAcc ev hstrict₂ yMat ι₁ d₁, map_bchProdAcc ev hstrict₂ yMat ι₂ d₁,
        hι₁, hι₂] at hR
      exact ⟨hL, hR⟩
    have hint_eq : ∀ (x : Fin d₁ ⊕ Fin d₁ → ℤ) (j : Fin d₂),
        MvPolynomial.eval (fun s ↦ (x s : ℝ)) (P_L j) =
          MvPolynomial.eval (fun s ↦ (x s : ℝ)) (P_R j) := by
      intro x j
      let kt : Fin d₁ → ℤ := fun a ↦ x (Sum.inl a)
      let ks : Fin d₁ → ℤ := fun a ↦ x (Sum.inr a)
      let tR : Fin d₁ → ℝ := fun a ↦ (kt a : ℝ)
      let sR : Fin d₁ → ℝ := fun a ↦ (ks a : ℝ)
      have hsum_eq : (fun u : Fin d₁ ⊕ Fin d₁ ↦ (x u : ℝ)) = Sum.elim tR sR := by
        ext u; cases u <;> rfl
      rw [hsum_eq, (hev_LR tR sR j).1, (hev_LR tR sR j).2]
      have hgN : QuotientGroup.malcevCoordInv X₁ tR ∈ N₁ := by
        rw [← SetLike.mem_coe, hN₁_eq]; exact ⟨tR, ⟨kt, rfl⟩, rfl⟩
      have hhN : QuotientGroup.malcevCoordInv X₁ sR ∈ N₁ := by
        rw [← SetLike.mem_coe, hN₁_eq]; exact ⟨sR, ⟨ks, rfl⟩, rfl⟩
      let x₁ : N₁ := ⟨_, hgN⟩; let y₁ : N₁ := ⟨_, hhN⟩
      have hmul_eq : Φ_fun (x₁.val * y₁.val) = Φ_fun x₁.val * Φ_fun y₁.val := by
        change Φ_fun ((x₁ * y₁).val) = _; rw [hΦ_ext (x₁ * y₁), map_mul, hΦ_ext x₁, hΦ_ext y₁]
      dsimp only [Φ_fun, x₁, y₁] at hmul_eq
      rw [← QuotientGroup.malcevCoordInv_malcevMul X₁ hstrict₁, hψ₁_left, hψ₁_left, hψ₁_left,
        hcoord_bch, hcoord_bch, hcoord_bch, ← QuotientGroup.lieExp_bchCoord X₂ hstrict₂] at hmul_eq
      have hv := hleft₂.injective hmul_eq
      simpa [map_sum, map_smul, X₂.repr_self, Finsupp.single_apply] using
        congrArg (fun v ↦ X₂.repr v j) hv
    intro g h
    let t := ψ₁ g; let s := ψ₁ h
    have hg_eq : g = QuotientGroup.malcevCoordInv X₁ t := (hψ₁_right g).symm
    have hh_eq : h = QuotientGroup.malcevCoordInv X₁ s := (hψ₁_right h).symm
    have hψ_mul : ψ₁ (g * h) = QuotientGroup.malcevMul c₁ t s := by
      rw [hg_eq, hh_eq, ← QuotientGroup.malcevCoordInv_malcevMul X₁ hstrict₁, hψ₁_left]
    dsimp only [Φ_fun]
    rw [hψ_mul, hcoord_bch, hcoord_bch, hcoord_bch, ← QuotientGroup.lieExp_bchCoord X₂ hstrict₂]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • X₂ j) ?_
    rw [← (hev_LR t s j).1, ← (hev_LR t s j).2]
    exact mvPolynomial_eval_eq_of_int_real (fun x ↦ hint_eq x j) (Sum.elim t s)
  let Φ : G₁ →* G₂ := ⟨⟨Φ_fun, hΦ_one⟩, hΦ_mul⟩
  have hΦ_smooth : ContMDiff (𝓡 d₁) (𝓡 d₂) ∞ Φ := by
    have hlist_smooth : ∀ l : List (G₁ → G₂),
        (∀ f ∈ l, ContMDiff (𝓡 d₁) (𝓡 d₂) ∞ f) →
          ContMDiff (𝓡 d₁) (𝓡 d₂) ∞ (fun g ↦ (l.map (· g)).prod) := by
      intro l; induction l with
      | nil => intro _; simpa using contMDiff_const
      | cons f tl ih =>
        intro hl
        simp only [List.map_cons, List.prod_cons]
        exact (hl f List.mem_cons_self).mul (ih fun f' hf' ↦ hl f' (List.mem_cons_of_mem f hf'))
    have hfn : (Φ : G₁ → G₂) =
        fun g ↦ ((List.ofFn fun r : Fin d₁ ↦ fun x : G₁ ↦
          lieExp (I := 𝓡 d₂) (ψ₁ x r • Y r)).map (· g)).prod := by
      ext g; change (List.ofFn _).prod = _; congr 1; rw [List.map_ofFn]; rfl
    rw [hfn]
    refine hlist_smooth _ fun f hf ↦ ?_
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hf
    let lin_r : (Fin d₁ → ℝ) →L[ℝ] L₂ :=
      (ContinuousLinearMap.proj (R := ℝ) r).smulRight (Y r)
    exact contMDiff_lieExp.comp (lin_r.contDiff.contMDiff.comp hψ₁_smooth)
  refine ⟨Φ, ⟨hΦ_smooth, hΦ_ext⟩, fun Ψ hΨ_cont hΨ_ext ↦ ?_⟩
  have hdiff_gen : ∀ r : Fin d₁,
      differentialHom (d₁ := d₁) (d₂ := d₂) Ψ hΨ_cont (X₁ r) = Y r := fun r ↦
    hleft₂.injective <| by
      rw [lieExp_differentialHom, show lieExp (I := 𝓡 d₁) (X₁ r) = (gen₁ r).val from rfl,
        hΨ_ext (gen₁ r), hright₂]
  ext g
  have hg_eq : g = (List.ofFn fun r : Fin d₁ ↦ lieExp (I := 𝓡 d₁) (ψ₁ g r • X₁ r)).prod :=
    (hψ₁_right g).symm
  conv_lhs => rw [hg_eq]
  rw [map_list_prod Ψ, List.map_ofFn]
  change (List.ofFn _).prod = (List.ofFn _).prod
  apply congrArg List.prod; apply congrArg List.ofFn; funext r
  simp only [Function.comp_apply]
  rw [← lieExp_differentialHom (d₁ := d₁) (d₂ := d₂) Ψ hΨ_cont, map_smul, hdiff_gen r]

end LieGroup
