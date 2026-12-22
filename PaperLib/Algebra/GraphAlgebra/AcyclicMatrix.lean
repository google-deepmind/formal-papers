module

public import PaperLib.Algebra.GraphAlgebra.LeavittPathAlgebra

import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import TauCeti.RepresentationTheory.Quiver.Acyclic.FinitePaths

/-!
# Abrams–Aranda Pino Finite Acyclic Matrix Decomposition of Leavitt Path Algebras

This module proves the Abrams–Aranda Pino finite acyclic matrix decomposition theorem: for any
finite acyclic quiver `V` over an arbitrary commutative ring `k`, `Quiver.LeavittPathAlgebra k V`
is explicitly isomorphic as a `k`-algebra to the finite product of full matrix algebras
`∀ s : {s : V // TauCeti.Quiver.IsSink s}, Matrix (SinkEndingPath s) (SinkEndingPath s) k` indexed
by the sinks of `V` and the directed paths ending at each sink:

1. **Sink-ending path spaces (`SinkEndingPath`)**: finiteness `finite_sinkEndingPath` under
   `TauCeti.Quiver.IsAcyclic V`, finiteness of the disjoint union of matrix-unit index pairs
   `finite_sigma_sinkEndingPath_prod`, and exact index cardinality
   `natCard_sigma_sinkEndingPath_prod`.
2. **Explicit `k`-algebra isomorphism (`acyclicMatrixAlgEquiv`)**: forward action on `vertex`,
   `arrow`, and `ghostArrow` (both in entrywise form and as `∑ᶠ` sums of `Matrix.single` matrix
   units) and inverse evaluation `(acyclicMatrixAlgEquiv k hacyc).symm` mapping each matrix unit
   `Pi.single s (Matrix.single ⟨v, β⟩ ⟨u, α⟩ 1)` to `normalFormMonomial k α β`.
3. **Canonical `k`-basis, freeness, finite generation, and `k`-rank formula**:
   `acyclicMatrixBasis`, `acyclicMatrixBasis_apply`, `moduleFree_of_isAcyclic`,
   `moduleFinite_of_isAcyclic`, `finrank_eq_finsum_sq_of_isAcyclic`, and concrete witnesses on
   `Quiver.OrientedA2`.

## Main declarations

* `Quiver.LeavittPathAlgebra.SinkEndingPath`, `Quiver.LeavittPathAlgebra.finite_sinkEndingPath`,
  `Quiver.LeavittPathAlgebra.finite_sigma_sinkEndingPath_prod`,
  `Quiver.LeavittPathAlgebra.natCard_sigma_sinkEndingPath_prod`.
* `Quiver.LeavittPathAlgebra.acyclicMatrixAlgEquiv`,
  `Quiver.LeavittPathAlgebra.acyclicMatrixAlgEquiv_vertex_eq_finsum`,
  `Quiver.LeavittPathAlgebra.acyclicMatrixAlgEquiv_arrow_eq_finsum`,
  `Quiver.LeavittPathAlgebra.acyclicMatrixAlgEquiv_ghostArrow_eq_finsum`,
  `Quiver.LeavittPathAlgebra.acyclicMatrixAlgEquiv_symm_single`.
* `Quiver.LeavittPathAlgebra.acyclicMatrixBasis`,
  `Quiver.LeavittPathAlgebra.acyclicMatrixBasis_apply`,
  `Quiver.LeavittPathAlgebra.moduleFree_of_isAcyclic`,
  `Quiver.LeavittPathAlgebra.moduleFinite_of_isAcyclic`,
  `Quiver.LeavittPathAlgebra.finrank_eq_finsum_sq_of_isAcyclic`.
* `Quiver.LeavittPathAlgebra.isAcyclic_orientedA2`,
  `Quiver.LeavittPathAlgebra.finrank_orientedA2_eq_four`.
-/

public section

universe u v w

namespace Quiver.LeavittPathAlgebra

/-! ### 1. Sink-ending path index types and cardinalities -/

section AcyclicPaths

variable {V : Type u} [Quiver.{v} V]

/-- The index type `𝒫_{→ s} = Σ u : V, Path u s.1` of all directed paths in `V` ending at a sink
`s : {s : V // TauCeti.Quiver.IsSink s}`. Defined as an `abbrev` so sigma projections `p.1`, `p.2`
and pair constructors `⟨u, α⟩` work transparently on matrix indices. -/
abbrev SinkEndingPath (s : {s : V // TauCeti.Quiver.IsSink s}) : Type (max u v) :=
  Σ u : V, Path u s.val

/-- On a finite acyclic quiver `V`, the type `SinkEndingPath s` of all directed paths ending at a
sink `s` is finite. -/
theorem finite_sinkEndingPath [Finite V] [∀ u v : V, Finite (u ⟶ v)]
    (hacyc : TauCeti.Quiver.IsAcyclic V) (s : {s : V // TauCeti.Quiver.IsSink s}) :
    Finite (SinkEndingPath s) := by
  have _ : Finite (Σ a b : V, Path a b) := TauCeti.finite_paths_of_isAcyclic hacyc
  exact Finite.of_injective
    (fun x : SinkEndingPath s ↦ (⟨x.1, s.val, x.2⟩ : Σ a b : V, Path a b))
    fun ⟨u₁, p₁⟩ ⟨u₂, p₂⟩ h ↦ by
      obtain ⟨rfl, hp⟩ := Sigma.mk.inj h
      obtain ⟨-, hp'⟩ := Sigma.mk.inj (eq_of_heq hp)
      exact Sigma.ext rfl (heq_of_eq (eq_of_heq hp'))

/-- On a finite acyclic quiver `V`, the disjoint union
`Σ s : {s : V // TauCeti.Quiver.IsSink s}, SinkEndingPath s × SinkEndingPath s` indexing all sink
matrix units is finite. -/
theorem finite_sigma_sinkEndingPath_prod [Finite V] [∀ u v : V, Finite (u ⟶ v)]
    (hacyc : TauCeti.Quiver.IsAcyclic V) :
    Finite (Σ s : {s : V // TauCeti.Quiver.IsSink s}, SinkEndingPath s × SinkEndingPath s) := by
  have _ : ∀ s : {s : V // TauCeti.Quiver.IsSink s}, Finite (SinkEndingPath s) :=
    finite_sinkEndingPath hacyc
  infer_instance

/-- **Cardinality of the acyclic sink-matrix basis index**: the total number of matrix-unit indices
across all sinks equals
`∑ᶠ s : {s : V // TauCeti.Quiver.IsSink s}, Nat.card (SinkEndingPath s) ^ 2`. -/
theorem natCard_sigma_sinkEndingPath_prod [Finite V] [∀ u v : V, Finite (u ⟶ v)]
    (hacyc : TauCeti.Quiver.IsAcyclic V) :
    Nat.card (Σ s : {s : V // TauCeti.Quiver.IsSink s}, SinkEndingPath s × SinkEndingPath s) =
      ∑ᶠ s : {s : V // TauCeti.Quiver.IsSink s}, Nat.card (SinkEndingPath s) ^ 2 := by
  let _ : Fintype {s : V // TauCeti.Quiver.IsSink s} := Fintype.ofFinite _
  have _ : ∀ s : {s : V // TauCeti.Quiver.IsSink s}, Finite (SinkEndingPath s) :=
    finite_sinkEndingPath hacyc
  rw [Nat.card_sigma, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Nat.card_prod, sq]

private theorem sinkEndingPath_prep_inj {s : {s : V // TauCeti.Quiver.IsSink s}} {u : V} :
    Function.Injective (fun x : Σ y : Star u, Path y.1 s.val ↦
      (⟨u, x.1.2.toPath.comp x.2⟩ : SinkEndingPath s)) := by
  rintro ⟨⟨v₁, e₁⟩, γ₁⟩ ⟨⟨v₂, e₂⟩, γ₂⟩ h
  have htot : (⟨u, s.val, e₁.toPath.comp γ₁⟩ : TauCeti.Quiver.TotalPath V) =
      ⟨u, s.val, e₂.toPath.comp γ₂⟩ := by
    obtain ⟨-, hp⟩ := Sigma.mk.inj h
    exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl hp))
  obtain ⟨hγ, he⟩ := TauCeti.Quiver.TotalPath.mk_toPath_comp_eq_mk_toPath_comp_iff.mp htot
  obtain ⟨rfl, he'⟩ := Sigma.mk.inj he
  obtain rfl := eq_of_heq he'
  obtain ⟨-, hγ'⟩ := Sigma.mk.inj hγ
  obtain ⟨-, hγ''⟩ := Sigma.mk.inj (eq_of_heq hγ')
  obtain rfl := eq_of_heq hγ''
  rfl

end AcyclicPaths

/-! ### 2. Sink-matrix Cuntz–Krieger representation and `acyclicMatrixAlgEquiv` -/

section AcyclicRawMatrices

variable (k : Type w) [CommRing k] {V : Type u} [Quiver.{v} V]

private noncomputable def acyclicVertexMat (s : {s : V // TauCeti.Quiver.IsSink s}) (u : V) :
    Matrix (SinkEndingPath s) (SinkEndingPath s) k :=
  Matrix.of fun p q ↦ by classical exact if p = q ∧ p.1 = u then 1 else 0

private noncomputable def acyclicArrowMat (s : {s : V // TauCeti.Quiver.IsSink s})
    {u v : V} (e : u ⟶ v) : Matrix (SinkEndingPath s) (SinkEndingPath s) k :=
  Matrix.of fun p q ↦ by
    classical exact if ∃ h : p.1 = v, q = ⟨u, e.toPath.comp (h ▸ p.2)⟩ then 1 else 0

private noncomputable def acyclicGhostArrowMat (s : {s : V // TauCeti.Quiver.IsSink s})
    {u v : V} (e : u ⟶ v) :
    Matrix (SinkEndingPath s) (SinkEndingPath s) k :=
  Matrix.transpose (acyclicArrowMat k s e)

private theorem acyclicVertexMat_apply (s : {s : V // TauCeti.Quiver.IsSink s}) (u : V)
    (p q : SinkEndingPath s) :
    acyclicVertexMat k s u p q = by classical exact if p = q ∧ p.1 = u then 1 else 0 := rfl

private theorem acyclicArrowMat_apply (s : {s : V // TauCeti.Quiver.IsSink s})
    {u v : V} (e : u ⟶ v) (p q : SinkEndingPath s) :
    acyclicArrowMat k s e p q =
      by classical exact if ∃ h : p.1 = v, q = ⟨u, e.toPath.comp (h ▸ p.2)⟩ then 1 else 0 := rfl

private theorem acyclicGhostArrowMat_apply (s : {s : V // TauCeti.Quiver.IsSink s})
    {u v : V} (e : u ⟶ v) (p q : SinkEndingPath s) :
    acyclicGhostArrowMat k s e p q =
      by classical exact if ∃ h : q.1 = v, p = ⟨u, e.toPath.comp (h ▸ q.2)⟩ then 1 else 0 := by
  change (acyclicArrowMat k s e).transpose p q = _
  rw [Matrix.transpose_apply, acyclicArrowMat_apply]

end AcyclicRawMatrices

section AcyclicDecomposition

variable (k : Type w) [CommRing k] {V : Type u} [Quiver.{v} V] [Finite V]
  [∀ u v : V, Finite (u ⟶ v)]

private theorem isUnitalCuntzKriegerFamily_acyclicMat (hacyc : TauCeti.Quiver.IsAcyclic V) :
    let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s') :=
      fun s' ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s')
    let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, DecidableEq (SinkEndingPath s') :=
      fun s' ↦ Classical.decEq (SinkEndingPath s')
    IsUnitalCuntzKriegerFamily (V := V)
      (fun u s ↦ acyclicVertexMat k s u)
      (fun _ _ e s ↦ acyclicArrowMat k s e)
      (fun _ _ e s ↦ acyclicGhostArrowMat k s e) := by
  classical
  let _ := Fintype.ofFinite V
  let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s') :=
    fun s' ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s')
  let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, DecidableEq (SinkEndingPath s') :=
    fun s' ↦ Classical.decEq (SinkEndingPath s')
  rw [isUnitalCuntzKriegerFamily_iff_sum]
  refine ⟨⟨fun u ↦ ?_, fun {u v} huv ↦ ?_, fun {u v} e ↦ ⟨?_, ?_, ?_, ?_⟩,
    fun {u v} e ↦ ?_, fun {u v₁ v₂} e f hne ↦ ?_, fun u hu ↦ ?_⟩, ?_⟩
  · funext s; ext p q
    simp only [Pi.mul_apply, Matrix.mul_apply, acyclicVertexMat_apply]
    by_cases hpq : p = q ∧ p.1 = u
    · obtain ⟨rfl, hpu⟩ := hpq
      rw [Finset.sum_eq_single p]
      · simp [hpu]
      · intro r _ hrp; simp [hrp.symm]
      · exact fun hp ↦ absurd (Finset.mem_univ p) hp
    · rw [ite_eq_right hpq]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hpr : p = r ∧ p.1 = u
      · obtain ⟨rfl, hpu⟩ := hpr; simp [hpu, show p ≠ q from fun h ↦ hpq ⟨h, hpu⟩]
      · simp [hpr]
  · funext s; ext p q
    simp only [Pi.mul_apply, Pi.zero_apply, Matrix.mul_apply, Matrix.zero_apply,
      acyclicVertexMat_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hpr : p = r ∧ p.1 = u
    · obtain ⟨rfl, hpu⟩ := hpr
      rw [ite_eq_right (fun h : p = q ∧ p.1 = v ↦ huv (hpu.symm.trans h.2)), mul_zero]
    · rw [ite_eq_right hpr, zero_mul]
  · funext s; ext p q
    simp only [Pi.mul_apply, Matrix.mul_apply, acyclicVertexMat_apply, acyclicArrowMat_apply]
    rw [Finset.sum_eq_single p]
    · by_cases hpv : p.1 = v <;> simp [hpv]
    · intro r _ hrp; simp [hrp.symm]
    · exact fun hp ↦ absurd (Finset.mem_univ p) hp
  · funext s; ext p q
    simp only [Pi.mul_apply, Matrix.mul_apply, acyclicVertexMat_apply, acyclicArrowMat_apply]
    rw [Finset.sum_eq_single q]
    · by_cases hcond : ∃ h : p.1 = v, q = ⟨u, e.toPath.comp (h ▸ p.2)⟩
      · obtain ⟨hpv, hq⟩ := hcond
        have hqu : q.1 = u := by rw [hq]
        rw [ite_eq_left ⟨hpv, hq⟩, ite_eq_left ⟨rfl, hqu⟩, mul_one]
      · rw [ite_eq_right hcond, zero_mul]
    · intro r _ hrq; simp [show ¬ (r = q ∧ r.1 = u) from fun h ↦ hrq h.1]
    · exact fun hq ↦ absurd (Finset.mem_univ q) hq
  · funext s; ext p q
    simp only [Pi.mul_apply, Matrix.mul_apply, acyclicVertexMat_apply, acyclicGhostArrowMat_apply]
    rw [Finset.sum_eq_single p]
    · by_cases hcond : ∃ h : q.1 = v, p = ⟨u, e.toPath.comp (h ▸ q.2)⟩
      · obtain ⟨hqv, hp⟩ := hcond
        have hpu : p.1 = u := by rw [hp]
        rw [ite_eq_left ⟨rfl, hpu⟩, ite_eq_left ⟨hqv, hp⟩, one_mul]
      · rw [ite_eq_right hcond, mul_zero]
    · intro r _ hrp; simp [hrp.symm]
    · exact fun hp ↦ absurd (Finset.mem_univ p) hp
  · funext s; ext p q
    simp only [Pi.mul_apply, Matrix.mul_apply, acyclicVertexMat_apply, acyclicGhostArrowMat_apply]
    rw [Finset.sum_eq_single q]
    · by_cases hqv : q.1 = v <;> simp [hqv]
    · intro r _ hrq; simp [show ¬ (r = q ∧ r.1 = v) from fun h ↦ hrq h.1]
    · exact fun hq ↦ absurd (Finset.mem_univ q) hq
  · funext s; ext p q
    simp only [Pi.mul_apply, Matrix.mul_apply, acyclicArrowMat_apply, acyclicGhostArrowMat_apply,
      acyclicVertexMat_apply]
    by_cases hpv : p.1 = v
    · rcases p with ⟨p₁, γ⟩
      dsimp only at hpv
      subst p₁
      let r₀ : SinkEndingPath s := ⟨u, e.toPath.comp γ⟩
      rw [Finset.sum_eq_single r₀]
      · by_cases hq : (⟨v, γ⟩ : SinkEndingPath s) = q
        · subst hq; simp [r₀]
        · have hne_q : ¬ (∃ h : q.1 = v, r₀ = ⟨u, e.toPath.comp (h ▸ q.2)⟩) := by
            rintro ⟨hq₁, hr₀⟩
            rcases q with ⟨q₁, γ'⟩
            dsimp only at hq₁
            subst q₁
            have hinj := sinkEndingPath_prep_inj (s := s) (u := u)
              (a₁ := ⟨⟨v, e⟩, γ⟩) (a₂ := ⟨⟨v, e⟩, γ'⟩) hr₀
            obtain ⟨-, hγ⟩ := Sigma.mk.inj hinj
            obtain rfl := eq_of_heq hγ
            exact hq rfl
          rw [ite_eq_right hne_q, mul_zero, ite_eq_right (fun h ↦ hq h.1)]
      · intro r _ hrr₀
        have hnot : ¬ (∃ h : v = v, r = ⟨u, e.toPath.comp (h ▸ γ)⟩) :=
          fun ⟨_, hr⟩ ↦ hrr₀ hr
        rw [ite_eq_right hnot, zero_mul]
      · intro hr₀; exact absurd (Finset.mem_univ r₀) hr₀
    · simp [hpv]
  · funext s; ext p q
    simp only [Pi.mul_apply, Pi.zero_apply, Matrix.mul_apply, Matrix.zero_apply,
      acyclicArrowMat_apply, acyclicGhostArrowMat_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hc1 : ∃ h : p.1 = v₁, r = ⟨u, e.toPath.comp (h ▸ p.2)⟩
    · obtain ⟨hp₁, rfl⟩ := hc1
      rcases p with ⟨p₁, γ₁⟩
      dsimp only at hp₁
      subst p₁
      have hnot2 : ¬ (∃ h : q.1 = v₂,
          (⟨u, e.toPath.comp γ₁⟩ : SinkEndingPath s) =
            ⟨u, f.toPath.comp (h ▸ q.2)⟩) := by
        rintro ⟨hq₂, heq⟩
        rcases q with ⟨q₁, γ₂⟩
        dsimp only at hq₂
        subst q₁
        have hinj := sinkEndingPath_prep_inj (s := s) (u := u)
          (a₁ := ⟨⟨v₁, e⟩, γ₁⟩) (a₂ := ⟨⟨v₂, f⟩, γ₂⟩) heq
        exact hne (Sigma.mk.inj hinj).1
      rw [ite_eq_right hnot2, mul_zero]
    · rw [ite_eq_right hc1, zero_mul]
  · have _ : Finite (Star u) := (isRegularVertex_iff_nonempty_star.mp hu).2
    let _ := Fintype.ofFinite (Star u)
    rw [finsum_eq_sum_of_fintype]
    funext s; ext p q
    simp only [Finset.sum_apply, Matrix.sum_apply, Pi.mul_apply, Matrix.mul_apply,
      acyclicGhostArrowMat_apply, acyclicArrowMat_apply, acyclicVertexMat_apply]
    by_cases hpq : p = q ∧ p.1 = u
    · obtain ⟨rfl, hpu⟩ := hpq
      rcases p with ⟨p₁, α⟩
      dsimp only at hpu
      subst p₁
      cases hs_eq : TauCeti.pathFirstArrowEquiv u s.val α with
      | inl h =>
        obtain ⟨h₁⟩ := h
        exact absurd (h₁ ▸ s.property) hu.not_isSink
      | inr y =>
        obtain ⟨v₀, e₀, γ₀⟩ := y
        have hα : α = e₀.toPath.comp γ₀ := by
          simpa [hs_eq] using ((TauCeti.pathFirstArrowEquiv u s.val).symm_apply_apply α).symm
        symm
        rw [Finset.sum_eq_single (⟨v₀, e₀⟩ : Star u)]
        · rw [Finset.sum_eq_single (⟨v₀, γ₀⟩ : SinkEndingPath s)]
          · simp [hα]
          · intro r _ hr
            have hnot : ¬ (∃ h : r.1 = v₀,
                (⟨u, α⟩ : SinkEndingPath s) = ⟨u, e₀.toPath.comp (h ▸ r.2)⟩) := by
              rintro ⟨hr₁, heq⟩
              rcases r with ⟨r₁, γ'⟩
              dsimp only at hr₁
              subst r₁
              rw [hα] at heq
              have hinj := sinkEndingPath_prep_inj (s := s) (u := u)
                (a₁ := ⟨⟨v₀, e₀⟩, γ₀⟩) (a₂ := ⟨⟨v₀, e₀⟩, γ'⟩) heq
              obtain ⟨-, hγ⟩ := Sigma.mk.inj hinj
              obtain rfl := eq_of_heq hγ
              exact hr rfl
            rw [ite_eq_right hnot, zero_mul]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro x _ hx
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hnot : ¬ (∃ h : r.1 = x.1,
              (⟨u, α⟩ : SinkEndingPath s) = ⟨u, x.2.toPath.comp (h ▸ r.2)⟩) := by
            rintro ⟨hr₁, heq⟩
            rcases r with ⟨r₁, γ'⟩
            dsimp only at hr₁
            subst r₁
            rw [hα] at heq
            have hinj := sinkEndingPath_prep_inj (s := s) (u := u)
              (a₁ := ⟨⟨v₀, e₀⟩, γ₀⟩) (a₂ := ⟨x, γ'⟩) heq
            exact hx (Sigma.mk.inj hinj).1.symm
          rw [ite_eq_right hnot, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right hpq]
      symm
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hc1 : ∃ h : r.1 = x.1, p = ⟨u, x.2.toPath.comp (h ▸ r.2)⟩
      · obtain ⟨hr₁, rfl⟩ := hc1
        have hnot2 : ¬ (∃ h : r.1 = x.1, q = ⟨u, x.2.toPath.comp (h ▸ r.2)⟩) := by
          rintro ⟨_, rfl⟩
          exact hpq ⟨rfl, rfl⟩
        rw [ite_eq_right hnot2, mul_zero]
      · rw [ite_eq_right hc1, zero_mul]
  · funext s; ext p q
    simp only [Finset.sum_apply, Matrix.sum_apply, acyclicVertexMat_apply,
      Pi.one_apply, Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq
      rw [Finset.sum_eq_single p.1]
      · simp
      · intro u _ hup; simp [hup.symm]
      · exact fun hp ↦ absurd (Finset.mem_univ p.1) hp
    · simp [hpq]

private noncomputable def toAcyclicMatrixAlgHom (hacyc : TauCeti.Quiver.IsAcyclic V) :
    let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s') :=
      fun s' ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s')
    let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, DecidableEq (SinkEndingPath s') :=
      fun s' ↦ Classical.decEq (SinkEndingPath s')
    LeavittPathAlgebra k V →ₐ[k]
      ∀ s : {s : V // TauCeti.Quiver.IsSink s}, Matrix (SinkEndingPath s) (SinkEndingPath s) k :=
  let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s') :=
    fun s' ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s')
  let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, DecidableEq (SinkEndingPath s') :=
    fun s' ↦ Classical.decEq (SinkEndingPath s')
  liftAlgHom k
    (fun u s ↦ acyclicVertexMat k s u)
    (fun _ _ e s ↦ acyclicArrowMat k s e)
    (fun _ _ e s ↦ acyclicGhostArrowMat k s e)
    (isUnitalCuntzKriegerFamily_acyclicMat k hacyc)

private noncomputable def fromAcyclicMatrixLinearMap (hacyc : TauCeti.Quiver.IsAcyclic V) :
    (∀ s : {s : V // TauCeti.Quiver.IsSink s}, Matrix (SinkEndingPath s) (SinkEndingPath s) k) →ₗ[k]
      LeavittPathAlgebra k V :=
  let _ : Fintype {s : V // TauCeti.Quiver.IsSink s} := Fintype.ofFinite _
  let _ : ∀ s : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s) :=
    fun s ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s)
  { toFun := fun M ↦ ∑ s : {s : V // TauCeti.Quiver.IsSink s},
      ∑ p : SinkEndingPath s, ∑ q : SinkEndingPath s, M s p q • normalFormMonomial k q.2 p.2
    map_add' := fun M N ↦ by
      simp only [Pi.add_apply, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r M ↦ by
      simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply,
        Finset.smul_sum] }

private theorem fromAcyclicMatrixLinearMap_apply (hacyc : TauCeti.Quiver.IsAcyclic V)
    (M : ∀ s : {s : V // TauCeti.Quiver.IsSink s}, Matrix (SinkEndingPath s) (SinkEndingPath s) k) :
    let _ : Fintype {s : V // TauCeti.Quiver.IsSink s} := Fintype.ofFinite _
    let _ : ∀ s : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s) :=
      fun s ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s)
    fromAcyclicMatrixLinearMap k hacyc M =
      ∑ s : {s : V // TauCeti.Quiver.IsSink s},
        ∑ p : SinkEndingPath s, ∑ q : SinkEndingPath s, M s p q • normalFormMonomial k q.2 p.2 :=
  rfl

private theorem acyclicRealPath_apply (hacyc : TauCeti.Quiver.IsAcyclic V)
    (s : {s : V // TauCeti.Quiver.IsSink s}) {u w : V} (α : Path u w)
    (p q : SinkEndingPath s) :
    let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s') :=
      fun s' ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s')
    let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, DecidableEq (SinkEndingPath s') :=
      fun s' ↦ Classical.decEq (SinkEndingPath s')
    ckRealPath (V := V) (fun x s' ↦ acyclicVertexMat k s' x)
        (fun _ _ e s' ↦ acyclicArrowMat k s' e) α s p q =
      by classical exact if ∃ h : p.1 = w, q = ⟨u, α.comp (h ▸ p.2)⟩ then 1 else 0 := by
  classical
  let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s') :=
    fun s' ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s')
  let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, DecidableEq (SinkEndingPath s') :=
    fun s' ↦ Classical.decEq (SinkEndingPath s')
  induction α generalizing p q with
  | nil =>
    simp only [ckRealPath_nil, acyclicVertexMat_apply, Path.nil_comp]
    congr 1
    rcases p with ⟨p₁, γ⟩
    rcases q with ⟨q₁, δ⟩
    exact propext ⟨fun ⟨hpq, hpu⟩ ↦ by
      dsimp only at hpu; subst p₁
      obtain ⟨rfl, hγ⟩ := Sigma.mk.inj hpq
      obtain rfl := eq_of_heq hγ
      exact ⟨rfl, rfl⟩,
      fun ⟨hpu, hq⟩ ↦ by dsimp only at hpu; subst p₁; exact ⟨hq.symm, rfl⟩⟩
  | @cons x y α' e ih =>
    simp only [ckRealPath_cons, Pi.mul_apply, Matrix.mul_apply, acyclicArrowMat_apply]
    by_cases hp : p.1 = y
    · rcases p with ⟨p₁, γ⟩
      dsimp only at hp
      subst p₁
      let r₀ : SinkEndingPath s := ⟨x, e.toPath.comp γ⟩
      rw [Finset.sum_eq_single r₀]
      · rw [ih r₀ q]
        have hcomp : α'.comp (e.toPath.comp γ) = (α'.cons e).comp γ := by
          rw [← Path.comp_assoc, Path.comp_toPath_eq_cons]
        simp [r₀, hcomp]
      · intro r _ hrr₀
        have hnot : ¬ (∃ h : y = y, r = ⟨x, e.toPath.comp (h ▸ γ)⟩) :=
          fun ⟨_, hr⟩ ↦ hrr₀ hr
        rw [ite_eq_right hnot, zero_mul]
      · intro hr₀; exact absurd (Finset.mem_univ r₀) hr₀
    · simp [hp]

private theorem acyclicGhostPath_apply (hacyc : TauCeti.Quiver.IsAcyclic V)
    (s : {s : V // TauCeti.Quiver.IsSink s}) {v w : V} (β : Path v w)
    (p q : SinkEndingPath s) :
    let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s') :=
      fun s' ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s')
    let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, DecidableEq (SinkEndingPath s') :=
      fun s' ↦ Classical.decEq (SinkEndingPath s')
    ckGhostPath (V := V) (fun x s' ↦ acyclicVertexMat k s' x)
        (fun _ _ e s' ↦ acyclicGhostArrowMat k s' e) β s p q =
      by classical exact if ∃ h : q.1 = w, p = ⟨v, β.comp (h ▸ q.2)⟩ then 1 else 0 := by
  classical
  let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s') :=
    fun s' ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s')
  let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, DecidableEq (SinkEndingPath s') :=
    fun s' ↦ Classical.decEq (SinkEndingPath s')
  induction β generalizing p q with
  | nil =>
    simp only [ckGhostPath_nil, acyclicVertexMat_apply, Path.nil_comp]
    congr 1
    rcases p with ⟨p₁, γ⟩
    rcases q with ⟨q₁, δ⟩
    exact propext ⟨fun ⟨hpq, hpu⟩ ↦ by
      dsimp only at hpu; subst p₁
      obtain ⟨rfl, hγ⟩ := Sigma.mk.inj hpq
      obtain rfl := eq_of_heq hγ
      exact ⟨rfl, rfl⟩,
      fun ⟨hqv, hp⟩ ↦ by dsimp only at hqv; subst q₁; exact ⟨hp, hp ▸ rfl⟩⟩
  | @cons x y β' e ih =>
    simp only [ckGhostPath_cons, Pi.mul_apply, Matrix.mul_apply, acyclicGhostArrowMat_apply]
    by_cases hq : q.1 = y
    · rcases q with ⟨q₁, γ⟩
      dsimp only at hq
      subst q₁
      let r₀ : SinkEndingPath s := ⟨x, e.toPath.comp γ⟩
      rw [Finset.sum_eq_single r₀]
      · rw [ih p r₀]
        have hcomp : β'.comp (e.toPath.comp γ) = (β'.cons e).comp γ := by
          rw [← Path.comp_assoc, Path.comp_toPath_eq_cons]
        simp [r₀, hcomp]
      · intro r _ hrr₀
        have hnot : ¬ (∃ h : y = y, r = ⟨x, e.toPath.comp (h ▸ γ)⟩) :=
          fun ⟨_, hr⟩ ↦ hrr₀ hr
        rw [ite_eq_right hnot, mul_zero]
      · intro hr₀; exact absurd (Finset.mem_univ r₀) hr₀
    · have hnot_rhs : ¬ (∃ h : q.1 = y, p = ⟨v, (β'.cons e).comp (h ▸ q.2)⟩) :=
        fun ⟨hqy, _⟩ ↦ hq hqy
      rw [ite_eq_right hnot_rhs]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hnot : ¬ (∃ h : q.1 = y, r = ⟨x, e.toPath.comp (h ▸ q.2)⟩) :=
        fun ⟨hqy, _⟩ ↦ hq hqy
      rw [ite_eq_right hnot, mul_zero]

private theorem toAcyclicMatrixAlgHom_normalFormMonomial_sink (hacyc : TauCeti.Quiver.IsAcyclic V)
    (s s' : {s : V // TauCeti.Quiver.IsSink s}) {u v : V} (α : Path u s.val) (β : Path v s.val)
    (p' q' : SinkEndingPath s') :
    toAcyclicMatrixAlgHom k hacyc (normalFormMonomial k α β) s' p' q' =
      by
        classical
        exact if hss : s = s' then
          if p' = hss ▸ (⟨v, β⟩ : SinkEndingPath s) ∧ q' = hss ▸ (⟨u, α⟩ : SinkEndingPath s)
          then 1 else 0
        else 0 := by
  classical
  let _ : ∀ s'' : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s'') :=
    fun s'' ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s'')
  let _ : ∀ s'' : {s : V // TauCeti.Quiver.IsSink s}, DecidableEq (SinkEndingPath s'') :=
    fun s'' ↦ Classical.decEq (SinkEndingPath s'')
  rw [normalFormMonomial_def, toAcyclicMatrixAlgHom, map_mul, liftAlgHom_ghostPath,
    liftAlgHom_realPath, Pi.mul_apply, Matrix.mul_apply]
  by_cases hss : s = s'
  · subst hss
    let r₀ : SinkEndingPath s := ⟨s.val, .nil⟩
    rw [Finset.sum_eq_single r₀]
    · rw [acyclicGhostPath_apply k hacyc s β p' r₀, acyclicRealPath_apply k hacyc s α r₀ q']
      simp only [r₀, Path.comp_nil, exists_prop, true_and, mul_ite, ite_mul, one_mul, zero_mul,
        mul_zero]
      by_cases hp : p' = ⟨v, β⟩ <;> by_cases hq : q' = ⟨u, α⟩ <;> simp [hp, hq]
    · intro r _ hrr₀
      rw [acyclicGhostPath_apply k hacyc s β p' r, acyclicRealPath_apply k hacyc s α r q']
      by_cases hrs : r.1 = s.val
      · rcases r with ⟨r₁, ρ⟩
        dsimp only at hrs
        subst r₁
        have hρ : ρ = .nil := hacyc.eq_nil ρ
        subst hρ
        exact absurd rfl hrr₀
      · simp [hrs]
    · intro hr₀; exact absurd (Finset.mem_univ r₀) hr₀
  · rw [dite_eq_right hss]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [acyclicGhostPath_apply k hacyc s' β p' r, acyclicRealPath_apply k hacyc s' α r q']
    by_cases hrs : r.1 = s.val
    · rcases r with ⟨r₁, ρ⟩
      dsimp only at hrs
      subst r₁
      exact absurd (Subtype.ext (s.property.eq_of_path ρ)) hss
    · simp [hrs]

private theorem to_comp_from_id (hacyc : TauCeti.Quiver.IsAcyclic V)
    (M : ∀ s : {s : V // TauCeti.Quiver.IsSink s}, Matrix (SinkEndingPath s) (SinkEndingPath s) k) :
    toAcyclicMatrixAlgHom k hacyc (fromAcyclicMatrixLinearMap k hacyc M) = M := by
  classical
  let _ : Fintype {s : V // TauCeti.Quiver.IsSink s} := Fintype.ofFinite _
  let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s') :=
    fun s' ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s')
  let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, DecidableEq (SinkEndingPath s') :=
    fun s' ↦ Classical.decEq (SinkEndingPath s')
  funext s'; ext p' q'
  rw [fromAcyclicMatrixLinearMap_apply]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single s']
  · rw [Finset.sum_eq_single p']
    · rw [Finset.sum_eq_single q']
      · rw [toAcyclicMatrixAlgHom_normalFormMonomial_sink k hacyc s' s' q'.2 p'.2 p' q']
        simp
      · intro q _ hqq'
        rw [toAcyclicMatrixAlgHom_normalFormMonomial_sink k hacyc s' s' q.2 p'.2 p' q']
        simp [hqq'.symm]
      · intro hq'; exact absurd (Finset.mem_univ q') hq'
    · intro p _ hpp'
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [toAcyclicMatrixAlgHom_normalFormMonomial_sink k hacyc s' s' q.2 p.2 p' q']
      simp [hpp'.symm]
    · intro hp'; exact absurd (Finset.mem_univ p') hp'
  · intro s _ hss'
    refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    rw [toAcyclicMatrixAlgHom_normalFormMonomial_sink k hacyc s s' q.2 p.2 p' q']
    simp [hss']
  · intro hs'; exact absurd (Finset.mem_univ s') hs'

private theorem from_single_sink (hacyc : TauCeti.Quiver.IsAcyclic V)
    [DecidableEq {s : V // TauCeti.Quiver.IsSink s}]
    (s : {s : V // TauCeti.Quiver.IsSink s}) [DecidableEq (SinkEndingPath s)]
    {u v : V} (α : Path u s.val) (β : Path v s.val) :
    fromAcyclicMatrixLinearMap k hacyc
      (Pi.single s (Matrix.single ⟨v, β⟩ ⟨u, α⟩ 1)) = normalFormMonomial k α β := by
  let _ : Fintype {s : V // TauCeti.Quiver.IsSink s} := Fintype.ofFinite _
  let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s') :=
    fun s' ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s')
  rw [fromAcyclicMatrixLinearMap_apply, Finset.sum_eq_single s]
  · rw [Pi.single_eq_same, Finset.sum_eq_single (⟨v, β⟩ : SinkEndingPath s)]
    · rw [Finset.sum_eq_single (⟨u, α⟩ : SinkEndingPath s)]
      · simp
      · intro q _ hq
        rw [Matrix.single_apply_of_col_ne _ _ hq.symm, zero_smul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro p _ hp
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [Matrix.single_apply_of_row_ne hp.symm, zero_smul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro s' _ hss'
    simp [Pi.single_eq_of_ne hss']
  · intro hs; exact absurd (Finset.mem_univ s) hs

private theorem from_comp_to_normalForm (hacyc : TauCeti.Quiver.IsAcyclic V)
    {u v w : V} (α : Path u w) (β : Path v w) :
    fromAcyclicMatrixLinearMap k hacyc
      (toAcyclicMatrixAlgHom k hacyc (normalFormMonomial k α β)) =
      normalFormMonomial k α β := by
  classical
  let _ := Fintype.ofFinite V
  let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s') :=
    fun s' ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s')
  let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, DecidableEq (SinkEndingPath s') :=
    fun s' ↦ Classical.decEq (SinkEndingPath s')
  suffices ∀ (d : ℕ) {u v w : V} (α : Path u w) (β : Path v w),
      (∀ (y : V) (p : Path w y), p.length ≤ d) →
      fromAcyclicMatrixLinearMap k hacyc
        (toAcyclicMatrixAlgHom k hacyc (normalFormMonomial k α β)) =
        normalFormMonomial k α β from
    this (Fintype.card V) α β fun y p ↦ Nat.le_of_lt (hacyc.length_lt_card p)
  intro d
  induction d with
  | zero =>
    intro u v w α β hbd
    have hsink : TauCeti.Quiver.IsSink w :=
      (TauCeti.Quiver.isSink_iff w).mpr fun b ↦ ⟨fun e ↦ by
        have h1 := hbd b e.toPath
        simp only [Path.length_toPath] at h1
        omega⟩
    let s₀ : {s : V // TauCeti.Quiver.IsSink s} := ⟨w, hsink⟩
    have hsingle : normalFormMonomial k α β =
        fromAcyclicMatrixLinearMap k hacyc
          (Pi.single s₀ (Matrix.single ⟨v, β⟩ ⟨u, α⟩ 1)) :=
      (from_single_sink k hacyc s₀ α β).symm
    rw [hsingle, to_comp_from_id]
  | succ d ih =>
    intro u v w α β hbd
    by_cases hsink : TauCeti.Quiver.IsSink w
    · let s₀ : {s : V // TauCeti.Quiver.IsSink s} := ⟨w, hsink⟩
      have hsingle : normalFormMonomial k α β =
          fromAcyclicMatrixLinearMap k hacyc
            (Pi.single s₀ (Matrix.single ⟨v, β⟩ ⟨u, α⟩ 1)) :=
        (from_single_sink k hacyc s₀ α β).symm
      rw [hsingle, to_comp_from_id]
    · have hreg : IsRegularVertex w := isRegularVertex_iff_not_isSink_of_finite.mpr hsink
      let _ : Fintype (Star w) := Fintype.ofFinite (Star w)
      have hghost_w : ghostPath k β * vertex k w = ghostPath k β := by
        rw [ghostPath_def]
        exact (isCuntzKriegerFamily_universal k V).ckGhostPath_mul_vertex β
      have hexpand : normalFormMonomial k α β =
          ∑ x : Star w, normalFormMonomial k (α.cons x.2) (β.cons x.2) := by
        calc normalFormMonomial k α β
          _ = (ghostPath k β * vertex k w) * realPath k α := by
            rw [normalFormMonomial_def, hghost_w]
          _ = ghostPath k β * (∑ x : Star w, ghostArrow k x.2 * arrow k x.2) * realPath k α := by
            rw [vertex_eq_sum_star k hreg]
          _ = ∑ x : Star w, normalFormMonomial k (α.cons x.2) (β.cons x.2) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp only [normalFormMonomial_def, ghostPath_cons, realPath_cons, mul_assoc]
      rw [hexpand, map_sum, map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ih (α.cons x.2) (β.cons x.2) fun y p ↦ ?_
      have hlen := hbd y (x.2.toPath.comp p)
      rw [Path.length_comp, Path.length_toPath] at hlen
      omega

private theorem from_comp_to_id (hacyc : TauCeti.Quiver.IsAcyclic V)
    (z : LeavittPathAlgebra k V) :
    fromAcyclicMatrixLinearMap k hacyc (toAcyclicMatrixAlgHom k hacyc z) = z := by
  let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s') :=
    fun s' ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s')
  let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, DecidableEq (SinkEndingPath s') :=
    fun s' ↦ Classical.decEq (SinkEndingPath s')
  have hspan : Submodule.span k (normalFormSet k V) ≤
      LinearMap.eqLocus
        ((fromAcyclicMatrixLinearMap k hacyc).comp (toAcyclicMatrixAlgHom k hacyc).toLinearMap)
        LinearMap.id := by
    rw [Submodule.span_le]
    intro x hx
    obtain ⟨u, v, w, α, β, rfl⟩ := (mem_normalFormSet_iff k).mp hx
    exact from_comp_to_normalForm k hacyc α β
  rw [span_normalFormSet_eq_top] at hspan
  exact hspan trivial

/-- **Abrams–Aranda Pino finite acyclic matrix decomposition**: for any finite acyclic quiver `V`
over a commutative ring `k`, `LeavittPathAlgebra k V` is explicitly isomorphic as a `k`-algebra to
the product
`∀ s : {s : V // TauCeti.Quiver.IsSink s}, Matrix (SinkEndingPath s) (SinkEndingPath s) k` of full
matrix algebras indexed by the sinks of `V`. -/
noncomputable def acyclicMatrixAlgEquiv (hacyc : TauCeti.Quiver.IsAcyclic V) :
    let _ : ∀ s : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s) :=
      fun s ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s)
    let _ : ∀ s : {s : V // TauCeti.Quiver.IsSink s}, DecidableEq (SinkEndingPath s) :=
      fun s ↦ Classical.decEq (SinkEndingPath s)
    LeavittPathAlgebra k V ≃ₐ[k]
      ∀ s : {s : V // TauCeti.Quiver.IsSink s}, Matrix (SinkEndingPath s) (SinkEndingPath s) k :=
  let _ : ∀ s : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s) :=
    fun s ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s)
  let _ : ∀ s : {s : V // TauCeti.Quiver.IsSink s}, DecidableEq (SinkEndingPath s) :=
    fun s ↦ Classical.decEq (SinkEndingPath s)
  AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofLinearMap
      (toAcyclicMatrixAlgHom k hacyc).toLinearMap
      (fromAcyclicMatrixLinearMap k hacyc)
      (LinearMap.ext (to_comp_from_id k hacyc))
      (LinearMap.ext (from_comp_to_id k hacyc)))
    (map_mul (toAcyclicMatrixAlgHom k hacyc))

private theorem acyclicMatrixAlgEquiv_vertex_eq_raw (hacyc : TauCeti.Quiver.IsAcyclic V)
    (u : V) (s : {s : V // TauCeti.Quiver.IsSink s}) :
    acyclicMatrixAlgEquiv k hacyc (vertex k u) s = acyclicVertexMat k s u := by
  let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s') :=
    fun s' ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s')
  let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, DecidableEq (SinkEndingPath s') :=
    fun s' ↦ Classical.decEq (SinkEndingPath s')
  change toAcyclicMatrixAlgHom k hacyc (vertex k u) s = _
  rw [toAcyclicMatrixAlgHom, liftAlgHom_vertex]

private theorem acyclicMatrixAlgEquiv_arrow_eq_raw (hacyc : TauCeti.Quiver.IsAcyclic V)
    {u v : V} (e : u ⟶ v) (s : {s : V // TauCeti.Quiver.IsSink s}) :
    acyclicMatrixAlgEquiv k hacyc (arrow k e) s = acyclicArrowMat k s e := by
  let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s') :=
    fun s' ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s')
  let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, DecidableEq (SinkEndingPath s') :=
    fun s' ↦ Classical.decEq (SinkEndingPath s')
  change toAcyclicMatrixAlgHom k hacyc (arrow k e) s = _
  rw [toAcyclicMatrixAlgHom, liftAlgHom_arrow]

private theorem acyclicMatrixAlgEquiv_ghostArrow_eq_raw (hacyc : TauCeti.Quiver.IsAcyclic V)
    {u v : V} (e : u ⟶ v) (s : {s : V // TauCeti.Quiver.IsSink s}) :
    acyclicMatrixAlgEquiv k hacyc (ghostArrow k e) s = acyclicGhostArrowMat k s e := by
  let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s') :=
    fun s' ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s')
  let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, DecidableEq (SinkEndingPath s') :=
    fun s' ↦ Classical.decEq (SinkEndingPath s')
  change toAcyclicMatrixAlgHom k hacyc (ghostArrow k e) s = _
  rw [toAcyclicMatrixAlgHom, liftAlgHom_ghostArrow]

/-- Matrix-entry evaluation of `acyclicMatrixAlgEquiv k hacyc (vertex k u)` at sink `s`: the
`(p, q)` entry is `1` when `p = q` and `p.1 = u`, and `0` otherwise. -/
theorem acyclicMatrixAlgEquiv_vertex_apply (hacyc : TauCeti.Quiver.IsAcyclic V)
    (u : V) (s : {s : V // TauCeti.Quiver.IsSink s}) (p q : SinkEndingPath s) :
    acyclicMatrixAlgEquiv k hacyc (vertex k u) s p q =
      by classical exact if p = q ∧ p.1 = u then 1 else 0 := by
  rw [acyclicMatrixAlgEquiv_vertex_eq_raw, acyclicVertexMat_apply]

/-- Matrix-unit sum formula for the `s`-component of `acyclicMatrixAlgEquiv k hacyc (vertex k u)`:
`p_u ↦ ∑ᶠ α : Path u s.1, E_{(u, α), (u, α)}`. -/
theorem acyclicMatrixAlgEquiv_vertex_eq_finsum (hacyc : TauCeti.Quiver.IsAcyclic V)
    (s : {s : V // TauCeti.Quiver.IsSink s}) (u : V) :
    let _ : DecidableEq (SinkEndingPath s) := Classical.decEq (SinkEndingPath s)
    acyclicMatrixAlgEquiv k hacyc (vertex k u) s =
      ∑ᶠ α : Path u s.val, Matrix.single (⟨u, α⟩ : SinkEndingPath s) ⟨u, α⟩ 1 := by
  intro _
  rw [acyclicMatrixAlgEquiv_vertex_eq_raw]
  have _ : Finite (SinkEndingPath s) := finite_sinkEndingPath hacyc s
  have _ : Finite (Path u s.val) :=
    Finite.of_injective (fun α : Path u s.val ↦ (⟨u, α⟩ : SinkEndingPath s))
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  let _ : Fintype (Path u s.val) := Fintype.ofFinite (Path u s.val)
  rw [finsum_eq_sum_of_fintype]
  ext p q
  simp only [acyclicVertexMat_apply, Matrix.sum_apply, Matrix.single_apply]
  by_cases hpq : p = q ∧ p.1 = u
  · obtain ⟨rfl, hpu⟩ := hpq
    rcases p with ⟨p₁, α⟩
    dsimp only at hpu
    subst p₁
    rw [Finset.sum_eq_single α]
    · simp
    · intro α' _ hα'
      have hne : ¬ ((⟨u, α'⟩ : SinkEndingPath s) = ⟨u, α⟩ ∧
          (⟨u, α'⟩ : SinkEndingPath s) = ⟨u, α⟩) :=
        fun ⟨h, _⟩ ↦ hα' (eq_of_heq (Sigma.mk.inj h).2)
      exact ite_eq_right hne
    · intro hmem; exact absurd (Finset.mem_univ α) hmem
  · rw [ite_eq_right hpq]
    symm
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hne : ¬ ((⟨u, α⟩ : SinkEndingPath s) = p ∧ (⟨u, α⟩ : SinkEndingPath s) = q) := by
      rintro ⟨rfl, rfl⟩
      exact hpq ⟨rfl, rfl⟩
    exact ite_eq_right hne

/-- Matrix-entry evaluation of `acyclicMatrixAlgEquiv k hacyc (arrow k e)` (`e : u ⟶ v`) at sink
`s`: the `(p, q)` entry is `1` when `p = ⟨v, γ⟩` and `q = ⟨u, e.toPath.comp γ⟩`, and `0`
otherwise. -/
theorem acyclicMatrixAlgEquiv_arrow_apply (hacyc : TauCeti.Quiver.IsAcyclic V)
    {u v : V} (e : u ⟶ v) (s : {s : V // TauCeti.Quiver.IsSink s}) (p q : SinkEndingPath s) :
    acyclicMatrixAlgEquiv k hacyc (arrow k e) s p q =
      by classical exact if ∃ h : p.1 = v, q = ⟨u, e.toPath.comp (h ▸ p.2)⟩ then 1 else 0 := by
  rw [acyclicMatrixAlgEquiv_arrow_eq_raw, acyclicArrowMat_apply]

/-- Matrix-unit sum formula for the `s`-component of `acyclicMatrixAlgEquiv k hacyc (arrow k e)`
(`e : u ⟶ v`): `s_e ↦ ∑ᶠ γ : Path v s.1, E_{(v, γ), (u, e · γ)}`. -/
theorem acyclicMatrixAlgEquiv_arrow_eq_finsum (hacyc : TauCeti.Quiver.IsAcyclic V)
    (s : {s : V // TauCeti.Quiver.IsSink s}) {u v : V} (e : u ⟶ v) :
    let _ : DecidableEq (SinkEndingPath s) := Classical.decEq (SinkEndingPath s)
    acyclicMatrixAlgEquiv k hacyc (arrow k e) s =
      ∑ᶠ γ : Path v s.val, Matrix.single (⟨v, γ⟩ : SinkEndingPath s) ⟨u, e.toPath.comp γ⟩ 1 := by
  intro _
  rw [acyclicMatrixAlgEquiv_arrow_eq_raw]
  have _ : Finite (SinkEndingPath s) := finite_sinkEndingPath hacyc s
  have _ : Finite (Path v s.val) :=
    Finite.of_injective (fun γ : Path v s.val ↦ (⟨v, γ⟩ : SinkEndingPath s))
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  let _ : Fintype (Path v s.val) := Fintype.ofFinite (Path v s.val)
  rw [finsum_eq_sum_of_fintype]
  ext p q
  simp only [acyclicArrowMat_apply, Matrix.sum_apply, Matrix.single_apply]
  by_cases hcond : ∃ h : p.1 = v, q = ⟨u, e.toPath.comp (h ▸ p.2)⟩
  · obtain ⟨hpv, rfl⟩ := hcond
    rcases p with ⟨p₁, γ⟩
    dsimp only at hpv
    subst p₁
    rw [Finset.sum_eq_single γ]
    · simp
    · intro γ' _ hγ'
      have hne : ¬ ((⟨v, γ'⟩ : SinkEndingPath s) = ⟨v, γ⟩ ∧
          (⟨u, e.toPath.comp γ'⟩ : SinkEndingPath s) = ⟨u, e.toPath.comp γ⟩) :=
        fun ⟨h, _⟩ ↦ hγ' (eq_of_heq (Sigma.mk.inj h).2)
      exact ite_eq_right hne
    · intro hmem; exact absurd (Finset.mem_univ γ) hmem
  · rw [ite_eq_right hcond]
    symm
    refine Finset.sum_eq_zero fun γ _ ↦ ?_
    have hne : ¬ ((⟨v, γ⟩ : SinkEndingPath s) = p ∧
        (⟨u, e.toPath.comp γ⟩ : SinkEndingPath s) = q) := by
      rintro ⟨rfl, rfl⟩
      exact hcond ⟨rfl, rfl⟩
    exact ite_eq_right hne

/-- Matrix-entry evaluation of `acyclicMatrixAlgEquiv k hacyc (ghostArrow k e)` (`e : u ⟶ v`) at
sink `s`: the `(p, q)` entry is `1` when `q = ⟨v, γ⟩` and `p = ⟨u, e.toPath.comp γ⟩`, and `0`
otherwise. -/
theorem acyclicMatrixAlgEquiv_ghostArrow_apply (hacyc : TauCeti.Quiver.IsAcyclic V)
    {u v : V} (e : u ⟶ v) (s : {s : V // TauCeti.Quiver.IsSink s}) (p q : SinkEndingPath s) :
    acyclicMatrixAlgEquiv k hacyc (ghostArrow k e) s p q =
      by classical exact if ∃ h : q.1 = v, p = ⟨u, e.toPath.comp (h ▸ q.2)⟩ then 1 else 0 := by
  rw [acyclicMatrixAlgEquiv_ghostArrow_eq_raw, acyclicGhostArrowMat_apply]

/-- Matrix-unit sum formula for the `s`-component of
`acyclicMatrixAlgEquiv k hacyc (ghostArrow k e)` (`e : u ⟶ v`):
`t_e ↦ ∑ᶠ γ : Path v s.1, E_{(u, e · γ), (v, γ)}`. -/
theorem acyclicMatrixAlgEquiv_ghostArrow_eq_finsum (hacyc : TauCeti.Quiver.IsAcyclic V)
    (s : {s : V // TauCeti.Quiver.IsSink s}) {u v : V} (e : u ⟶ v) :
    let _ : DecidableEq (SinkEndingPath s) := Classical.decEq (SinkEndingPath s)
    acyclicMatrixAlgEquiv k hacyc (ghostArrow k e) s =
      ∑ᶠ γ : Path v s.val, Matrix.single (⟨u, e.toPath.comp γ⟩ : SinkEndingPath s) ⟨v, γ⟩ 1 := by
  let _ : DecidableEq (SinkEndingPath s) := Classical.decEq (SinkEndingPath s)
  rw [acyclicMatrixAlgEquiv_ghostArrow_eq_raw]
  have _ : Finite (SinkEndingPath s) := finite_sinkEndingPath hacyc s
  have _ : Finite (Path v s.val) :=
    Finite.of_injective (fun γ : Path v s.val ↦ (⟨v, γ⟩ : SinkEndingPath s))
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  let _ : Fintype (Path v s.val) := Fintype.ofFinite (Path v s.val)
  change (acyclicArrowMat k s e).transpose = _
  have harr : acyclicArrowMat k s e =
      ∑ᶠ γ : Path v s.val, Matrix.single (⟨v, γ⟩ : SinkEndingPath s) ⟨u, e.toPath.comp γ⟩ 1 := by
    simpa only [acyclicMatrixAlgEquiv_arrow_eq_raw] using
      acyclicMatrixAlgEquiv_arrow_eq_finsum k hacyc s e
  rw [harr, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun γ _ ↦ Matrix.transpose_single _ _ _

/-- **Inverse of `acyclicMatrixAlgEquiv` on matrix units**: the `(⟨v, β⟩, ⟨u, α⟩)` matrix unit in
the `s`-sink factor maps under `(acyclicMatrixAlgEquiv k hacyc).symm` to the normal-form monomial
`normalFormMonomial k α β = τ(β) * σ(α)`. -/
@[simp]
theorem acyclicMatrixAlgEquiv_symm_single (hacyc : TauCeti.Quiver.IsAcyclic V)
    (s : {s : V // TauCeti.Quiver.IsSink s}) {u v : V} (α : Path u s.val) (β : Path v s.val) :
    let _ : DecidableEq {s' : V // TauCeti.Quiver.IsSink s'} := Classical.decEq _
    let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s') :=
      fun s' ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s')
    let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, DecidableEq (SinkEndingPath s') :=
      fun s' ↦ Classical.decEq (SinkEndingPath s')
    (acyclicMatrixAlgEquiv k hacyc).symm
      (Pi.single s (Matrix.single ⟨v, β⟩ ⟨u, α⟩ 1)) = normalFormMonomial k α β := by
  intro _ _ _
  exact from_single_sink k hacyc s α β

/-- Explicit coordinate-sum formula for `(acyclicMatrixAlgEquiv k hacyc).symm` on an arbitrary
family `M` of sink matrices. -/
theorem acyclicMatrixAlgEquiv_symm_apply (hacyc : TauCeti.Quiver.IsAcyclic V)
    (M : ∀ s : {s : V // TauCeti.Quiver.IsSink s},
      Matrix (SinkEndingPath s) (SinkEndingPath s) k) :
    let _ : Fintype {s : V // TauCeti.Quiver.IsSink s} := Fintype.ofFinite _
    let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s') :=
      fun s' ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s')
    let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, DecidableEq (SinkEndingPath s') :=
      fun s' ↦ Classical.decEq (SinkEndingPath s')
    (acyclicMatrixAlgEquiv k hacyc).symm M = ∑ s : {s : V // TauCeti.Quiver.IsSink s},
      ∑ p : SinkEndingPath s, ∑ q : SinkEndingPath s, M s p q • normalFormMonomial k q.2 p.2 := by
  rfl

/-! ### 3. Canonical `k`-basis, freeness, finite generation, and `k`-rank -/

/-- **Canonical `k`-basis of `LeavittPathAlgebra k V` for a finite acyclic quiver `V`**, indexed
by `Σ s : {s : V // TauCeti.Quiver.IsSink s}, SinkEndingPath s × SinkEndingPath s` and sending
`⟨s, (⟨v, β⟩, ⟨u, α⟩)⟩` to `normalFormMonomial k α β`. -/
noncomputable def acyclicMatrixBasis (hacyc : TauCeti.Quiver.IsAcyclic V) :
    Module.Basis (Σ s : {s : V // TauCeti.Quiver.IsSink s}, SinkEndingPath s × SinkEndingPath s)
      k (LeavittPathAlgebra k V) :=
  let _ : Fintype {s : V // TauCeti.Quiver.IsSink s} := Fintype.ofFinite _
  let _ : ∀ s : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s) :=
    fun s ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s)
  let _ : ∀ s : {s : V // TauCeti.Quiver.IsSink s}, DecidableEq (SinkEndingPath s) :=
    fun s ↦ Classical.decEq (SinkEndingPath s)
  (Pi.basis fun s : {s : V // TauCeti.Quiver.IsSink s} ↦
    Matrix.stdBasis k (SinkEndingPath s) (SinkEndingPath s)).map
    (acyclicMatrixAlgEquiv k hacyc).symm.toLinearEquiv

/-- Each basis vector `acyclicMatrixBasis k hacyc ⟨s, (p, q)⟩` evaluates to the common-head
normal-form monomial `normalFormMonomial k q.2 p.2 = τ(p.2) * σ(q.2)` at sink `s`. -/
@[simp, grind =]
theorem acyclicMatrixBasis_apply (hacyc : TauCeti.Quiver.IsAcyclic V)
    (x : Σ s : {s : V // TauCeti.Quiver.IsSink s}, SinkEndingPath s × SinkEndingPath s) :
    acyclicMatrixBasis k hacyc x = normalFormMonomial k x.2.2.2 x.2.1.2 := by
  classical
  rcases x with ⟨s, ⟨⟨v, β⟩, ⟨u, α⟩⟩⟩
  let _ : Fintype {s : V // TauCeti.Quiver.IsSink s} := Fintype.ofFinite _
  let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, Fintype (SinkEndingPath s') :=
    fun s' ↦ @Fintype.ofFinite _ (finite_sinkEndingPath hacyc s')
  let _ : ∀ s' : {s : V // TauCeti.Quiver.IsSink s}, DecidableEq (SinkEndingPath s') :=
    fun s' ↦ Classical.decEq (SinkEndingPath s')
  change (acyclicMatrixAlgEquiv k hacyc).symm
    (Pi.basis (fun s' : {s : V // TauCeti.Quiver.IsSink s} ↦
      Matrix.stdBasis k (SinkEndingPath s') (SinkEndingPath s')) ⟨s, (⟨v, β⟩, ⟨u, α⟩)⟩) =
    normalFormMonomial k α β
  rw [Pi.basis_apply, Matrix.stdBasis_eq_single]
  exact from_single_sink k hacyc s α β

/-- Over any commutative ring `k`, `LeavittPathAlgebra k V` of a finite acyclic quiver `V` is a
free `k`-module. -/
theorem moduleFree_of_isAcyclic (hacyc : TauCeti.Quiver.IsAcyclic V) :
    Module.Free k (LeavittPathAlgebra k V) :=
  Module.Free.of_basis (acyclicMatrixBasis k hacyc)

/-- Over any commutative ring `k`, `LeavittPathAlgebra k V` of a finite acyclic quiver `V` is a
finitely generated `k`-module. -/
theorem moduleFinite_of_isAcyclic (hacyc : TauCeti.Quiver.IsAcyclic V) :
    Module.Finite k (LeavittPathAlgebra k V) := by
  have _ := finite_sigma_sinkEndingPath_prod hacyc
  exact Module.Finite.of_basis (acyclicMatrixBasis k hacyc)

/-- **Abrams–Aranda Pino rank formula**: over any nontrivial commutative ring `k`, the free
`k`-rank `Module.finrank k (LeavittPathAlgebra k V)` of a finite acyclic quiver `V` equals
`∑ᶠ s : {s : V // TauCeti.Quiver.IsSink s}, Nat.card (SinkEndingPath s) ^ 2`. -/
theorem finrank_eq_finsum_sq_of_isAcyclic [Nontrivial k] (hacyc : TauCeti.Quiver.IsAcyclic V) :
    Module.finrank k (LeavittPathAlgebra k V) =
      ∑ᶠ s : {s : V // TauCeti.Quiver.IsSink s}, Nat.card (SinkEndingPath s) ^ 2 := by
  rw [Module.finrank_eq_nat_card_basis (acyclicMatrixBasis k hacyc),
    natCard_sigma_sinkEndingPath_prod hacyc]

end AcyclicDecomposition

/-! ### 4. Concrete acyclic witnesses on `Quiver.OrientedA2` -/

section OrientedA2AcyclicWitnesses

/-- `Quiver.OrientedA2` (`v₀ ⟶ v₁`) is acyclic. -/
theorem isAcyclic_orientedA2 : TauCeti.Quiver.IsAcyclic OrientedA2 := by
  rw [TauCeti.Quiver.isAcyclic_def]
  intro u p
  cases p with
  | nil => rfl
  | cons p' e => cases e; cases p' with | cons _ f => cases f

/-- Over any nontrivial commutative ring `k`, `LeavittPathAlgebra k OrientedA2` has free `k`-rank
`4 = 2²` (corresponding to the two paths `ε_{v₁}` and `edge` ending at the unique sink `v₁`). -/
theorem finrank_orientedA2_eq_four (k : Type w) [CommRing k] [Nontrivial k] :
    Module.finrank k (LeavittPathAlgebra k OrientedA2) = 4 := by
  have heq := (orientedA2AlgEquiv k).toLinearEquiv.finrank_eq
  rw [heq, Module.finrank_eq_card_basis (Matrix.stdBasis k (Fin 2) (Fin 2))]
  decide

end OrientedA2AcyclicWitnesses

end Quiver.LeavittPathAlgebra
