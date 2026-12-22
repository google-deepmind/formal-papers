module

public import PaperLib.Combinatorics.SimpleGraph.SubconstituentAlgebra.Basic
public import Mathlib.Algebra.FreeMonoid.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Terwilliger's Commutativity and Thinness Equivalences

For a connected finite simple graph `G : SimpleGraph V` and base vertex `α : V`, this module
establishes Terwilliger's characterizations of thinness at `α` under standard Lean axioms:

- `SimpleGraph.IsBalancedRL`, `SimpleGraph.evalRL`: balanced words in `raisingMatrix G α` and
  `loweringMatrix G α`.
- `SimpleGraph.evalRL_comm_subconstituentProj_of_balanced`: balanced words commute with every
  dual idempotent $E_i^*(\alpha)$.
- `SimpleGraph.isThinAt_iff_comm_sandwich`: `G.IsThinAt α` if and only if every compressed
  algebra $E_i^*(\alpha) T(G, \alpha) E_i^*(\alpha)$ ($0 \le i \le \mathrm{diam}(G)$) is
  commutative.
- `SimpleGraph.commute_evalRL_of_isThinAt`: if `G` is connected and thin at `α`, then any two
  balanced words in $R(\alpha)$ and $L(\alpha)$ commute.
- `SimpleGraph.comm_sandwich_iff_balanced_commute`: when `G` is connected and bipartite,
  compressed commutativity holds if and only if any two balanced words in $R(\alpha)$ and
  $L(\alpha)$ commute.
- `SimpleGraph.isThinAt_iff_balanced_commute`: when `G` is connected and bipartite, `G.IsThinAt α`
  holds if and only if any two balanced words in $R(\alpha)$ and $L(\alpha)$ commute.

## Main declarations

- `SimpleGraph.IsBalancedRL`, `SimpleGraph.evalRL`,
  `SimpleGraph.evalRL_mem_subconstituentAlgebra`.
- `SimpleGraph.isThinAt_iff_comm_sandwich`,
  `SimpleGraph.evalRL_comm_subconstituentProj_of_balanced`,
  `SimpleGraph.commute_evalRL_of_isThinAt`,
  `SimpleGraph.comm_sandwich_iff_balanced_commute`,
  `SimpleGraph.isThinAt_iff_balanced_commute`.

## References

* Erika Pirnes, *Minimal relations for the balanced algebra*, arXiv:2305.00102 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Matrix InnerProductSpace

namespace SimpleGraph

section TerwilligerEquivalence

/-- A word `w : FreeMonoid Bool` is *balanced* if it contains equally many lowering letters
(`false`) and raising letters (`true`). -/
@[expose] def IsBalancedRL (w : FreeMonoid Bool) : Prop :=
  w.toList.count false = w.toList.count true

/-- Definitional expansion of `SimpleGraph.IsBalancedRL`. -/
theorem isBalancedRL_def (w : FreeMonoid Bool) :
    IsBalancedRL w ↔ w.toList.count false = w.toList.count true := Iff.rfl

/-- The empty word is balanced. -/
@[simp]
theorem isBalancedRL_one : IsBalancedRL (1 : FreeMonoid Bool) := by simp [isBalancedRL_def]

/-- Concatenation of two balanced words is balanced. -/
theorem isBalancedRL_mul {w₁ w₂ : FreeMonoid Bool} (h₁ : IsBalancedRL w₁)
    (h₂ : IsBalancedRL w₂) : IsBalancedRL (w₁ * w₂) := by
  simp only [isBalancedRL_def, FreeMonoid.toList_mul, List.count_append] at h₁ h₂ ⊢; omega

section EvalRL

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Evaluation homomorphism from words over `Bool` (`true` for raising $R$, `false` for
lowering $L$) into `Matrix V V ℂ`. -/
noncomputable def evalRL (G : SimpleGraph V) (α : V) : FreeMonoid Bool →* Matrix V V ℂ :=
  FreeMonoid.lift fun b ↦ if b then raisingMatrix G α else loweringMatrix G α

/-- Definitional expansion of `SimpleGraph.evalRL`. -/
theorem evalRL_def (G : SimpleGraph V) (α : V) :
    evalRL G α =
      FreeMonoid.lift fun b ↦ if b then raisingMatrix G α else loweringMatrix G α := by rfl

/-- Evaluating the empty word under `SimpleGraph.evalRL` yields the identity matrix. -/
@[simp]
theorem evalRL_one (G : SimpleGraph V) (α : V) : evalRL G α 1 = 1 := by exact map_one _

/-- Evaluating the singleton word `true` under `SimpleGraph.evalRL` yields `raisingMatrix G α`. -/
@[simp]
theorem evalRL_of_true (G : SimpleGraph V) (α : V) :
    evalRL G α (FreeMonoid.of true) = raisingMatrix G α := by simp [evalRL_def]

/-- Evaluating the singleton word `false` under `SimpleGraph.evalRL` yields
`loweringMatrix G α`. -/
@[simp]
theorem evalRL_of_false (G : SimpleGraph V) (α : V) :
    evalRL G α (FreeMonoid.of false) = loweringMatrix G α := by simp [evalRL_def]

/-- For a connected finite graph `G`, every word evaluation `evalRL G α w` belongs to
`SimpleGraph.subconstituentAlgebra`. -/
theorem evalRL_mem_subconstituentAlgebra {G : SimpleGraph V} (hconn : G.Connected) (α : V)
    (w : FreeMonoid Bool) : evalRL G α w ∈ subconstituentAlgebra G α := by
  induction w using FreeMonoid.inductionOn' with
  | one => rw [evalRL_one]; exact Subalgebra.one_mem _
  | of_mul b w ih =>
    rw [map_mul]; refine Subalgebra.mul_mem _ ?_ ih
    cases b
    · simpa using loweringMatrix_mem_subconstituentAlgebra hconn α
    · simpa using raisingMatrix_mem_subconstituentAlgebra hconn α

end EvalRL

private noncomputable def perpSubmodule {V : Type*} [Fintype V] (W : Submodule ℂ (V → ℂ)) :
    Submodule ℂ (V → ℂ) :=
  ((W.map (WithLp.linearEquiv 2 ℂ (V → ℂ)).symm.toLinearMap :
    Submodule ℂ (EuclideanSpace ℂ V)))ᗮ.map (WithLp.linearEquiv 2 ℂ (V → ℂ)).toLinearMap

private lemma inner_toLp_mulVec_right {V : Type*} [Fintype V] (A : Matrix V V ℂ) (x y : V → ℂ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 (A *ᵥ y)⟫_ℂ =
      ⟪WithLp.toLp 2 (Aᴴ *ᵥ x), WithLp.toLp 2 y⟫_ℂ := by
  rw [EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp]
  have hstar : star (Aᴴ *ᵥ x) = star x ᵥ* A := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [hstar, dotProduct_comm (A *ᵥ y) (star x), Matrix.dotProduct_mulVec,
    dotProduct_comm (star x ᵥ* A) y]

private lemma isSubconstituentModule_perp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {α : V} {W : Submodule ℂ (V → ℂ)}
    (hW : IsSubconstituentModule G α W) : IsSubconstituentModule G α (perpSubmodule W) := by
  let e := (WithLp.linearEquiv 2 ℂ (V → ℂ)).symm
  intro t ht v hv
  simp only [perpSubmodule, Submodule.mem_map, LinearEquiv.coe_toLinearMap] at hv ⊢
  obtain ⟨y, hy, rfl⟩ := hv
  refine ⟨e (t *ᵥ e.symm y), ?_, e.symm_apply_apply _⟩
  rw [Submodule.mem_orthogonal]; intro z hz; rw [Submodule.mem_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have h4 : y = WithLp.toLp 2 (e.symm y) := (e.apply_symm_apply y).symm
  change ⟪WithLp.toLp 2 w, WithLp.toLp 2 (t *ᵥ e.symm y)⟫_ℂ = 0
  rw [inner_toLp_mulVec_right, ← h4]
  exact hy (e (tᴴ *ᵥ w))
    (Submodule.mem_map_of_mem (hW tᴴ (conjTranspose_mem_subconstituentAlgebra ht) w hw))

private lemma isCompl_perpSubmodule {V : Type*} [Fintype V] (W : Submodule ℂ (V → ℂ)) :
    IsCompl W (perpSubmodule W) := by
  let U : Submodule ℂ (EuclideanSpace ℂ V) :=
    W.map (WithLp.linearEquiv 2 ℂ (V → ℂ)).symm.toLinearMap
  have hmap : U.map (WithLp.linearEquiv 2 ℂ (V → ℂ)).toLinearMap = W := by ext x; simp [U]
  have hcompl := (Submodule.orderIsoMapComap
    (WithLp.linearEquiv 2 ℂ (V → ℂ))).isCompl_iff.mp U.isCompl_orthogonal
  change IsCompl (U.map (WithLp.linearEquiv 2 ℂ (V → ℂ)).toLinearMap) (perpSubmodule W) at hcompl
  rwa [hmap] at hcompl

private lemma foldr_sup_le {V : Type*} {L : List (Submodule ℂ (V → ℂ))}
    {P : Submodule ℂ (V → ℂ)} (hL : ∀ W ∈ L, W ≤ P) : L.foldr (· ⊔ ·) ⊥ ≤ P := by
  induction L with
  | nil => simp
  | cons W L ih =>
    simp only [List.foldr_cons]
    exact sup_le (hL W List.mem_cons_self) (ih fun W' hW' ↦ hL W' (List.mem_cons_of_mem _ hW'))

private lemma exists_list_irreducible_sup_eq_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : V) :
    ∀ (n : ℕ) (K : Submodule ℂ (V → ℂ)),
      Module.finrank ℂ K = n → IsSubconstituentModule G α K →
      ∃ L : List (Submodule ℂ (V → ℂ)),
        (∀ W ∈ L, IsIrreducibleSubconstituentModule G α W) ∧ L.foldr (· ⊔ ·) ⊥ = K := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hn hK
    by_cases hbot : K = ⊥
    · subst hbot; exact ⟨[], by simp, rfl⟩
    · by_cases hirr : IsIrreducibleSubconstituentModule G α K
      · exact ⟨[K], by simpa using hirr, by simp⟩
      · rw [isIrreducibleSubconstituentModule_def] at hirr; push Not at hirr
        obtain ⟨W', hW', hW'K, hW'bot, hW'ne⟩ := hirr hK hbot
        let K₂ : Submodule ℂ (V → ℂ) := K ⊓ perpSubmodule W'
        have hfinW' : Module.finrank ℂ W' < n :=
          hn ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hW'K hW'ne)
        have hK₂_ne : K₂ ≠ K := by
          intro heq
          have hdisj : Disjoint W' (perpSubmodule W') := (isCompl_perpSubmodule W').disjoint
          have hle : W' ≤ perpSubmodule W' := fun x hx ↦ (heq ▸ (hW'K hx)).2
          apply hW'bot; rw [Submodule.eq_bot_iff]; intro x hx
          exact Submodule.disjoint_def.mp hdisj x hx (hle hx)
        have hfinK₂ : Module.finrank ℂ K₂ < n :=
          hn ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left hK₂_ne)
        have hK₂_sub : IsSubconstituentModule G α K₂ := fun t ht v hv ↦
          ⟨hK t ht v hv.1, isSubconstituentModule_perp hW' t ht v hv.2⟩
        obtain ⟨L₁, hL₁, hsup₁⟩ := ih (Module.finrank ℂ W') hfinW' W' rfl hW'
        obtain ⟨L₂, hL₂, hsup₂⟩ := ih (Module.finrank ℂ K₂) hfinK₂ K₂ rfl hK₂_sub
        refine ⟨L₁ ++ L₂, fun W hW ↦ (List.mem_append.mp hW).elim (hL₁ W) (hL₂ W), ?_⟩
        have hfold : ∀ (A B : List (Submodule ℂ (V → ℂ))),
            (A ++ B).foldr (· ⊔ ·) ⊥ = A.foldr (· ⊔ ·) ⊥ ⊔ B.foldr (· ⊔ ·) ⊥ := by
          intro A B; induction A with | nil => simp | cons a as iha => simp [iha, sup_assoc]
        rw [hfold, hsup₁, hsup₂]
        have hmod := sup_inf_assoc_of_le (perpSubmodule W') hW'K
        rw [(isCompl_perpSubmodule W').sup_eq_top, top_inf_eq, inf_comm] at hmod; exact hmod.symm

private lemma commute_end_of_finrank_le_one {V : Type*} [Finite V] {M : Submodule ℂ (V → ℂ)}
    (hdim : Module.finrank ℂ M ≤ 1) (f g : Module.End ℂ M) : Commute f g := by
  let _ := Fintype.ofFinite V
  ext x; rw [mul_apply_eq_comp, mul_apply_eq_comp]
  by_cases hnt : Nontrivial M
  · obtain ⟨v, hv0⟩ := exists_ne (0 : M)
    have htop : Submodule.span ℂ ({v} : Set M) = ⊤ := by
      refine eq_top_iff.mpr (Submodule.eq_of_le_of_finrank_le le_top ?_).symm.le
      rw [finrank_top ℂ M, finrank_span_singleton hv0]; exact hdim
    have hv : ∀ y : M, ∃ c : ℂ, c • v = y := fun y ↦
      Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top)
    obtain ⟨a, ha⟩ := hv (f v); obtain ⟨b, hb⟩ := hv (g v); obtain ⟨c, rfl⟩ := hv x
    simp only [map_smul, ← ha, ← hb, smul_smul, mul_comm c a, mul_comm c b]; ring_nf
  · rcases not_nontrivial_iff_subsingleton.mp hnt with ⟨hsub⟩
    exact congrFun (congrArg Subtype.val (hsub (f (g x)) (g (f x)))) _

section SandwichAndBalanced

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sandwich_mulVec_proj_eq {G : SimpleGraph V} {α : V}
    (i : ℕ) (s : Matrix V V ℂ) (x : V → ℂ) :
    (subconstituentProj G α i * s * subconstituentProj G α i) *ᵥ
        (subconstituentProj G α i *ᵥ x) =
      (subconstituentProj G α i * s * subconstituentProj G α i) *ᵥ x := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, subconstituentProj_mul_self]

private lemma sandwich_mapsTo_inter {G : SimpleGraph V} {α : V} {i : ℕ}
    (hi : i ≤ G.diam) {s : Matrix V V ℂ} (hs : s ∈ subconstituentAlgebra G α)
    {W : Submodule ℂ (V → ℂ)} (hW : IsSubconstituentModule G α W) :
    ∀ x ∈ W ⊓ LinearMap.range (subconstituentProj G α i).mulVecLin,
      (subconstituentProj G α i * s * subconstituentProj G α i) *ᵥ x ∈
        W ⊓ LinearMap.range (subconstituentProj G α i).mulVecLin := by
  intro x hx; have hEi := subconstituentProj_mem_subconstituentAlgebra G α hi
  refine ⟨hW _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hEi hs) hEi) x hx.1, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]; exact LinearMap.mem_range_self _ _

private lemma sandwich_comm_on_irreducible {G : SimpleGraph V} {α : V}
    (hthin : G.IsThinAt α) {i : ℕ} (hi : i ≤ G.diam)
    {s t : Matrix V V ℂ} (hs : s ∈ subconstituentAlgebra G α)
    (ht : t ∈ subconstituentAlgebra G α) {W : Submodule ℂ (V → ℂ)}
    (hW : IsIrreducibleSubconstituentModule G α W) (w : V → ℂ) (hw : w ∈ W) :
    ((subconstituentProj G α i * s * subconstituentProj G α i) *
      (subconstituentProj G α i * t * subconstituentProj G α i)) *ᵥ w =
    ((subconstituentProj G α i * t * subconstituentProj G α i) *
      (subconstituentProj G α i * s * subconstituentProj G α i)) *ᵥ w := by
  let A := subconstituentProj G α i * s * subconstituentProj G α i
  let B := subconstituentProj G α i * t * subconstituentProj G α i
  let M : Submodule ℂ (V → ℂ) := W ⊓ LinearMap.range (subconstituentProj G α i).mulVecLin
  have hA : ∀ x ∈ M, A *ᵥ x ∈ M := sandwich_mapsTo_inter hi hs hW.1
  have hB : ∀ x ∈ M, B *ᵥ x ∈ M := sandwich_mapsTo_inter hi ht hW.1
  have hcomm_end := commute_end_of_finrank_le_one (hthin W hW i hi)
    (A.mulVecLin.restrict hA) (B.mulVecLin.restrict hB)
  have hm : subconstituentProj G α i *ᵥ w ∈ M :=
    ⟨hW.1 _ (subconstituentProj_mem_subconstituentAlgebra G α hi) w hw,
      LinearMap.mem_range_self _ w⟩
  have hABm := congrArg Subtype.val (DFunLike.congr_fun hcomm_end.eq ⟨_, hm⟩)
  change A *ᵥ (B *ᵥ (subconstituentProj G α i *ᵥ w)) =
    B *ᵥ (A *ᵥ (subconstituentProj G α i *ᵥ w)) at hABm
  have hA' : A *ᵥ (subconstituentProj G α i *ᵥ w) = A *ᵥ w := sandwich_mulVec_proj_eq i s w
  have hB' : B *ᵥ (subconstituentProj G α i *ᵥ w) = B *ᵥ w := sandwich_mulVec_proj_eq i t w
  change (A * B) *ᵥ w = (B * A) *ᵥ w
  rw [← Matrix.mulVec_mulVec, ← hB', hABm, hA', Matrix.mulVec_mulVec]

private lemma span_sandwich_eq_of_irreducible {G : SimpleGraph V} {α : V}
    {W : Submodule ℂ (V → ℂ)} (hW : IsIrreducibleSubconstituentModule G α W)
    {i : ℕ} (hi : i ≤ G.diam) {v₀ : V → ℂ} (hv₀W : v₀ ∈ W) (hv₀ne : v₀ ≠ 0)
    (hv₀proj : subconstituentProj G α i *ᵥ v₀ = v₀) :
    W ⊓ LinearMap.range (subconstituentProj G α i).mulVecLin =
      Submodule.span ℂ {x : V → ℂ |
        ∃ t ∈ subconstituentAlgebra G α,
          x = (subconstituentProj G α i * t * subconstituentProj G α i) *ᵥ v₀} := by
  let W₀ : Submodule ℂ (V → ℂ) :=
    Submodule.span ℂ {x : V → ℂ | ∃ t ∈ subconstituentAlgebra G α, x = t *ᵥ v₀}
  have hW₀_le : W₀ ≤ W := Submodule.span_le.mpr (by rintro x ⟨t, ht, rfl⟩; exact hW.1 t ht v₀ hv₀W)
  have hW₀_sub : IsSubconstituentModule G α W₀ := by
    intro s hs x hx
    refine Submodule.span_induction (p := fun y _ ↦ s *ᵥ y ∈ W₀) ?_ (by simp)
      (fun _ _ _ _ hy hz ↦ by rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hy hz)
      (fun c _ _ hy ↦ by rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hy) hx
    rintro y ⟨t, ht, rfl⟩; rw [Matrix.mulVec_mulVec]
    exact Submodule.subset_span ⟨s * t, Subalgebra.mul_mem _ hs ht, rfl⟩
  have hW₀_ne : W₀ ≠ ⊥ := fun hbot ↦ hv₀ne <| by
    have hv₀_mem : v₀ ∈ W₀ := Submodule.subset_span ⟨1, Subalgebra.one_mem _, by simp⟩
    rwa [hbot, Submodule.mem_bot] at hv₀_mem
  have hW₀_eq : W₀ = W := (hW.2.2 W₀ hW₀_sub hW₀_le).resolve_left hW₀_ne
  refine le_antisymm ?_ (Submodule.span_le.mpr (by
    rintro x ⟨t, ht, rfl⟩
    exact sandwich_mapsTo_inter hi ht hW.1 v₀ ⟨hv₀W, LinearMap.mem_range.mpr ⟨v₀, hv₀proj⟩⟩))
  intro m hm; obtain ⟨hmW, ⟨u, rfl⟩⟩ := hm; rw [Matrix.mulVecLin_apply]
  have hprojm : subconstituentProj G α i *ᵥ (subconstituentProj G α i *ᵥ u) =
      subconstituentProj G α i *ᵥ u := by rw [Matrix.mulVec_mulVec, subconstituentProj_mul_self]
  rw [← hprojm]
  refine Submodule.span_induction
    (p := fun y _ ↦ subconstituentProj G α i *ᵥ y ∈ Submodule.span ℂ {x : V → ℂ |
      ∃ t ∈ subconstituentAlgebra G α,
        x = (subconstituentProj G α i * t * subconstituentProj G α i) *ᵥ v₀})
    ?_ (by simp)
    (fun _ _ _ _ hy hz ↦ by rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hy hz)
    (fun c _ _ hy ↦ by rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hy)
    (hW₀_eq ▸ hmW)
  rintro y ⟨t, ht, rfl⟩
  have heq : subconstituentProj G α i *ᵥ (t *ᵥ v₀) =
      (subconstituentProj G α i * t * subconstituentProj G α i) *ᵥ v₀ := by
    calc subconstituentProj G α i *ᵥ (t *ᵥ v₀)
        = subconstituentProj G α i *ᵥ (t *ᵥ (subconstituentProj G α i *ᵥ v₀)) := by rw [hv₀proj]
      _ = (subconstituentProj G α i * t * subconstituentProj G α i) *ᵥ v₀ := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [heq]; exact Submodule.subset_span ⟨t, ht, rfl⟩

private lemma sandwich_acts_as_scalar_of_comm {G : SimpleGraph V} {α : V}
    (hcomm : ∀ i ≤ G.diam, ∀ s ∈ subconstituentAlgebra G α, ∀ t ∈ subconstituentAlgebra G α,
      Commute (subconstituentProj G α i * s * subconstituentProj G α i)
        (subconstituentProj G α i * t * subconstituentProj G α i))
    {W : Submodule ℂ (V → ℂ)} (hW : IsIrreducibleSubconstituentModule G α W)
    {i : ℕ} (hi : i ≤ G.diam)
    (hM_ne : W ⊓ LinearMap.range (subconstituentProj G α i).mulVecLin ≠ ⊥)
    {t : Matrix V V ℂ} (ht : t ∈ subconstituentAlgebra G α) :
    ∃ μ : ℂ, ∀ x ∈ W ⊓ LinearMap.range (subconstituentProj G α i).mulVecLin,
      (subconstituentProj G α i * t * subconstituentProj G α i) *ᵥ x = μ • x := by
  let M : Submodule ℂ (V → ℂ) := W ⊓ LinearMap.range (subconstituentProj G α i).mulVecLin
  let B_t := subconstituentProj G α i * t * subconstituentProj G α i
  have hBt_maps : ∀ x ∈ M, B_t *ᵥ x ∈ M := sandwich_mapsTo_inter hi ht hW.1
  have hnt : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hM_ne
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (B_t.mulVecLin.restrict hBt_maps)
  rw [Module.End.hasEigenvalue_iff, ne_eq, Submodule.eq_bot_iff] at hμ; push Not at hμ
  obtain ⟨⟨w, hwM⟩, hweq, hwne⟩ := hμ
  have hwne0 : w ≠ 0 := fun h ↦ hwne (Subtype.ext h)
  rw [Module.End.mem_eigenspace_iff] at hweq
  have hw_eig : B_t *ᵥ w = μ • w := Subtype.ext_iff.mp hweq
  have hwproj : subconstituentProj G α i *ᵥ w = w := by
    obtain ⟨u, hu⟩ := hwM.2
    rw [← hu, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, subconstituentProj_mul_self]
  have hM_span := span_sandwich_eq_of_irreducible hW hi hwM.1 hwne0 hwproj
  refine ⟨μ, fun x hx ↦ ?_⟩
  refine Submodule.span_induction (p := fun z _ ↦ B_t *ᵥ z = μ • z) ?_ (by simp)
    (fun _ _ _ _ hy hz ↦ by rw [Matrix.mulVec_add, hy, hz, smul_add])
    (fun c _ _ hy ↦ by rw [Matrix.mulVec_smul, hy, smul_comm]) (hM_span ▸ hx)
  rintro y ⟨s, hs, rfl⟩
  have hcs := (hcomm i hi s hs t ht).eq
  change (subconstituentProj G α i * s * subconstituentProj G α i) * B_t =
    B_t * (subconstituentProj G α i * s * subconstituentProj G α i) at hcs
  rw [Matrix.mulVec_mulVec, ← hcs, ← Matrix.mulVec_mulVec, hw_eig, Matrix.mulVec_smul]

/-- **Terwilliger's compressed-commutativity equivalence**: for a connected finite simple graph `G`
and base vertex `α`, `G` is thin at `α` if and only if for every `0 ≤ i ≤ G.diam`, the compressed
algebra $E_i^*(\alpha) T(G, \alpha) E_i^*(\alpha)$ is commutative. -/
theorem isThinAt_iff_comm_sandwich {G : SimpleGraph V} {α : V} (hconn : G.Connected) :
    G.IsThinAt α ↔
      ∀ i ≤ G.diam, ∀ s ∈ G.subconstituentAlgebra α, ∀ t ∈ G.subconstituentAlgebra α,
        Commute (G.subconstituentProj α i * s * G.subconstituentProj α i)
          (G.subconstituentProj α i * t * G.subconstituentProj α i) := by
  have hne_conn : Nonempty V := hconn.nonempty
  constructor
  · intro hthin i hi s hs t ht
    let A := subconstituentProj G α i * s * subconstituentProj G α i
    let B := subconstituentProj G α i * t * subconstituentProj G α i
    obtain ⟨L, hL_irr, hL_sup⟩ :=
      exists_list_irreducible_sup_eq_aux G α (Module.finrank ℂ (V → ℂ)) ⊤
        (finrank_top ℂ (V → ℂ)) (fun _ _ _ _ ↦ Submodule.mem_top)
    have hker : LinearMap.ker (A * B - B * A).mulVecLin = ⊤ := by
      rw [eq_top_iff, ← hL_sup]; refine foldr_sup_le fun W hW w hw ↦ ?_
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero]
      exact sandwich_comm_on_irreducible hthin hi hs ht (hL_irr W hW) w hw
    ext k j
    have hj : Pi.single j (1 : ℂ) ∈ LinearMap.ker (A * B - B * A).mulVecLin :=
      hker ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero,
      Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hj
    exact congrFun hj k
  · intro hcomm W hW i hi
    let M : Submodule ℂ (V → ℂ) := W ⊓ LinearMap.range (subconstituentProj G α i).mulVecLin
    by_cases hM_bot : M = ⊥
    · rw [show Module.finrank ℂ M = 0 from by rw [hM_bot, finrank_bot]]; exact Nat.zero_le 1
    · obtain ⟨v₀, hv₀M, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM_bot
      have hv₀proj : subconstituentProj G α i *ᵥ v₀ = v₀ := by
        obtain ⟨u, hu⟩ := hv₀M.2
        rw [← hu, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, subconstituentProj_mul_self]
      have hM_span := span_sandwich_eq_of_irreducible hW hi hv₀M.1 hv₀ne hv₀proj
      have hle : M ≤ Submodule.span ℂ ({v₀} : Set (V → ℂ)) := by
        dsimp only [M]; rw [hM_span, Submodule.span_le]; rintro x ⟨t, ht, rfl⟩
        obtain ⟨μ, hμ⟩ := sandwich_acts_as_scalar_of_comm hcomm hW hi hM_bot ht
        rw [hμ v₀ hv₀M, SetLike.mem_coe]
        exact Submodule.smul_mem _ μ (Submodule.subset_span (Set.mem_singleton v₀))
      exact (Submodule.finrank_mono hle).trans (finrank_span_singleton hv₀ne).le

private def netShiftRL (w : FreeMonoid Bool) : ℤ :=
  (w.toList.count true : ℤ) - (w.toList.count false : ℤ)

private lemma netShiftRL_one : netShiftRL (1 : FreeMonoid Bool) = 0 := by simp [netShiftRL]

private lemma netShiftRL_of_mul (b : Bool) (w : FreeMonoid Bool) :
    netShiftRL (FreeMonoid.of b * w) = netShiftRL w + if b then 1 else -1 := by
  cases b <;> simp [netShiftRL, FreeMonoid.toList_mul] <;> omega

private lemma isBalancedRL_iff_netShiftRL_eq_zero (w : FreeMonoid Bool) :
    IsBalancedRL w ↔ netShiftRL w = 0 := by rw [isBalancedRL_def, netShiftRL]; omega

private lemma evalRL_mul_projZ (G : SimpleGraph V) (α : V) (w : FreeMonoid Bool) (k : ℤ) :
    evalRL G α w * SimpleGraph.projZ G α k =
      SimpleGraph.projZ G α (k + netShiftRL w) * evalRL G α w := by
  induction w using FreeMonoid.inductionOn' generalizing k with
  | one => simp [netShiftRL_one]
  | of_mul b w ih =>
    rw [map_mul, Matrix.mul_assoc, ih k, ← Matrix.mul_assoc, netShiftRL_of_mul]
    cases b
    · have h1 : k + netShiftRL w = (k + netShiftRL w - 1) + 1 := by omega
      have h2 : k + (netShiftRL w + if false then (1 : ℤ) else -1) =
          k + netShiftRL w - 1 := by simp; omega
      rw [evalRL_of_false, h2]; nth_rw 1 [h1]
      rw [← SimpleGraph.projZ_mul_loweringMatrix, Matrix.mul_assoc]
    · have h1 : k + netShiftRL w = (k + netShiftRL w + 1) - 1 := by omega
      have h2 : k + (netShiftRL w + if true then (1 : ℤ) else -1) =
          k + netShiftRL w + 1 := by simp; omega
      rw [evalRL_of_true, h2]; nth_rw 1 [h1]
      rw [← SimpleGraph.projZ_mul_raisingMatrix, Matrix.mul_assoc]

/-- Every balanced word in `raisingMatrix G α` and `loweringMatrix G α` commutes with every
subconstituent projection `subconstituentProj G α i`. -/
theorem evalRL_comm_subconstituentProj_of_balanced (G : SimpleGraph V) (α : V)
    {w : FreeMonoid Bool} (hw : IsBalancedRL w) (i : ℕ) :
    Commute (evalRL G α w) (subconstituentProj G α i) := by
  rw [Commute, SemiconjBy, ← SimpleGraph.projZ_natCast, evalRL_mul_projZ,
    (isBalancedRL_iff_netShiftRL_eq_zero w).mp hw, add_zero]

private lemma proj_mul_evalRL_mul_proj (G : SimpleGraph V) (α : V)
    (w : FreeMonoid Bool) (i : ℕ) :
    subconstituentProj G α i * evalRL G α w * subconstituentProj G α i =
      if netShiftRL w = 0 then evalRL G α w * subconstituentProj G α i else 0 := by
  rw [← SimpleGraph.projZ_natCast, Matrix.mul_assoc, evalRL_mul_projZ, ← Matrix.mul_assoc,
    SimpleGraph.projZ_mul_projZ]
  split_ifs with h1 h2 h2
  · have hnet : netShiftRL w = 0 := by omega
    rw [hnet, add_zero, SimpleGraph.projZ_natCast]
  · exfalso; apply h2; omega
  · exfalso; apply h1; omega
  · simp

private lemma projZ_mul_mem_span {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite)
    (α : V) {s : Matrix V V ℂ} (hs : s ∈ subconstituentAlgebra G α) :
    ∀ k : ℤ, SimpleGraph.projZ G α k * s ∈
      Submodule.span ℂ {M : Matrix V V ℂ |
        ∃ (w : FreeMonoid Bool) (k' : ℤ), M = evalRL G α w * SimpleGraph.projZ G α k'} := by
  rw [subconstituentAlgebra_eq_adjoin_raising_lowering hconn hbip α] at hs
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    intro k; rcases hx with (rfl | rfl) | hx
    · rw [SimpleGraph.projZ_mul_raisingMatrix]
      exact Submodule.subset_span ⟨FreeMonoid.of true, k - 1, by simp⟩
    · rw [SimpleGraph.projZ_mul_loweringMatrix]
      exact Submodule.subset_span ⟨FreeMonoid.of false, k + 1, by simp⟩
    · rw [Finset.mem_coe, Finset.mem_image] at hx; obtain ⟨j, _, rfl⟩ := hx
      rw [← SimpleGraph.projZ_natCast, SimpleGraph.projZ_mul_projZ]
      split_ifs
      · exact Submodule.subset_span ⟨1, k, by simp⟩
      · exact Submodule.zero_mem _
  | algebraMap r =>
    intro k; rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨1, k, by simp⟩)
  | add x y _ _ hx hy => intro k; rw [Matrix.mul_add]; exact Submodule.add_mem _ (hx k) (hy k)
  | mul x y _ _ hx hy =>
    intro k; rw [← Matrix.mul_assoc]
    refine Submodule.span_induction (p := fun A _ ↦ A * y ∈ Submodule.span ℂ {M : Matrix V V ℂ |
      ∃ (w : FreeMonoid Bool) (k' : ℤ), M = evalRL G α w * SimpleGraph.projZ G α k'}) ?_ (by simp)
      (fun _ _ _ _ hA hB ↦ by rw [Matrix.add_mul]; exact Submodule.add_mem _ hA hB)
      (fun c _ _ hA ↦ by rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c hA) (hx k)
    rintro M ⟨w₁, k₁, rfl⟩; rw [Matrix.mul_assoc]
    refine Submodule.span_induction
      (p := fun B _ ↦ evalRL G α w₁ * B ∈ Submodule.span ℂ {M : Matrix V V ℂ |
        ∃ (w : FreeMonoid Bool) (k' : ℤ), M = evalRL G α w * SimpleGraph.projZ G α k'}) ?_
      (by simp) (fun _ _ _ _ hA hB ↦ by rw [Matrix.mul_add]; exact Submodule.add_mem _ hA hB)
      (fun c _ _ hA ↦ by rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hA) (hy k₁)
    rintro N ⟨w₂, k₂, rfl⟩; rw [← Matrix.mul_assoc, ← map_mul]
    exact Submodule.subset_span ⟨w₁ * w₂, k₂, rfl⟩

private lemma sandwich_mem_balanced_span {G : SimpleGraph V} (hconn : G.Connected)
    (hbip : G.IsBipartite) (α : V) (i : ℕ) {s : Matrix V V ℂ}
    (hs : s ∈ subconstituentAlgebra G α) :
    subconstituentProj G α i * s * subconstituentProj G α i ∈
      Submodule.span ℂ {M : Matrix V V ℂ |
        ∃ w : FreeMonoid Bool, IsBalancedRL w ∧ M = evalRL G α w * subconstituentProj G α i} := by
  have h1 : subconstituentProj G α i * s * subconstituentProj G α i =
      subconstituentProj G α i *
        ((SimpleGraph.projZ G α (i : ℤ) * s) * SimpleGraph.projZ G α (i : ℤ)) := by
    nth_rw 1 [← subconstituentProj_mul_self G α i]
    simp only [Matrix.mul_assoc, SimpleGraph.projZ_natCast]
  rw [h1]
  refine Submodule.span_induction
    (p := fun A _ ↦ subconstituentProj G α i * (A * SimpleGraph.projZ G α (i : ℤ)) ∈
      Submodule.span ℂ {M : Matrix V V ℂ |
        ∃ w : FreeMonoid Bool, IsBalancedRL w ∧ M = evalRL G α w * subconstituentProj G α i})
    ?_ (by simp)
    (fun _ _ _ _ hA hB ↦ by rw [Matrix.add_mul, Matrix.mul_add]; exact Submodule.add_mem _ hA hB)
    (fun c _ _ hA ↦ by rw [Matrix.smul_mul, Matrix.mul_smul]; exact Submodule.smul_mem _ c hA)
    (projZ_mul_mem_span hconn hbip α hs (i : ℤ))
  rintro M ⟨w, k', rfl⟩; rw [Matrix.mul_assoc, SimpleGraph.projZ_mul_projZ]
  split_ifs with hk'
  · subst hk'; rw [SimpleGraph.projZ_natCast, ← Matrix.mul_assoc, proj_mul_evalRL_mul_proj]
    split_ifs with hnet
    · exact Submodule.subset_span ⟨w, (isBalancedRL_iff_netShiftRL_eq_zero w).mpr hnet, rfl⟩
    · simp
  · simp

private lemma evalRL_mul_evalRL_eq_sum_sandwich {G : SimpleGraph V} {α : V} (hconn : G.Connected)
    {w₁ w₂ : FreeMonoid Bool} (hw₁ : IsBalancedRL w₁) (hw₂ : IsBalancedRL w₂) :
    evalRL G α w₁ * evalRL G α w₂ =
      ∑ i ∈ Finset.range (G.diam + 1),
        (subconstituentProj G α i * evalRL G α w₁ * subconstituentProj G α i) *
        (subconstituentProj G α i * evalRL G α w₂ * subconstituentProj G α i) := by
  calc evalRL G α w₁ * evalRL G α w₂
      = (evalRL G α w₁ * evalRL G α w₂) *
          ∑ i ∈ Finset.range (G.diam + 1), subconstituentProj G α i := by
        rw [sum_subconstituentProj_eq_one hconn, Matrix.mul_one]
    _ = ∑ i ∈ Finset.range (G.diam + 1),
          evalRL G α w₁ * evalRL G α w₂ * subconstituentProj G α i := Matrix.mul_sum _ _ _
    _ = ∑ i ∈ Finset.range (G.diam + 1),
          (subconstituentProj G α i * evalRL G α w₁ * subconstituentProj G α i) *
          (subconstituentProj G α i * evalRL G α w₂ * subconstituentProj G α i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hc₁ := (evalRL_comm_subconstituentProj_of_balanced G α hw₁ i).eq
        have hc₂ := (evalRL_comm_subconstituentProj_of_balanced G α hw₂ i).eq
        have h1 : subconstituentProj G α i * evalRL G α w₁ * subconstituentProj G α i =
            evalRL G α w₁ * subconstituentProj G α i := by
          rw [← hc₁, Matrix.mul_assoc, subconstituentProj_mul_self]
        have h2 : subconstituentProj G α i * evalRL G α w₂ * subconstituentProj G α i =
            subconstituentProj G α i * evalRL G α w₂ := by
          rw [Matrix.mul_assoc, hc₂, ← Matrix.mul_assoc, subconstituentProj_mul_self]
        rw [h1, h2]
        calc evalRL G α w₁ * evalRL G α w₂ * subconstituentProj G α i
            = evalRL G α w₁ * (subconstituentProj G α i * evalRL G α w₂) := by
              rw [Matrix.mul_assoc, hc₂]
          _ = evalRL G α w₁ * (subconstituentProj G α i * subconstituentProj G α i) *
                evalRL G α w₂ := by rw [subconstituentProj_mul_self, Matrix.mul_assoc]
          _ = (evalRL G α w₁ * subconstituentProj G α i) *
                (subconstituentProj G α i * evalRL G α w₂) := by simp only [Matrix.mul_assoc]

/-- On any connected finite simple graph `G` that is thin at `α`, any two balanced words in the
raising and lowering matrices commute. -/
theorem commute_evalRL_of_isThinAt {G : SimpleGraph V} {α : V} (hconn : G.Connected)
    (hthin : G.IsThinAt α) {w₁ w₂ : FreeMonoid Bool}
    (hw₁ : IsBalancedRL w₁) (hw₂ : IsBalancedRL w₂) :
    Commute (G.evalRL α w₁) (G.evalRL α w₂) := by
  have hsand := (isThinAt_iff_comm_sandwich hconn).mp hthin
  rw [Commute, SemiconjBy, evalRL_mul_evalRL_eq_sum_sandwich hconn hw₁ hw₂,
    evalRL_mul_evalRL_eq_sum_sandwich hconn hw₂ hw₁]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact (hsand i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    (evalRL G α w₁) (evalRL_mem_subconstituentAlgebra hconn α w₁)
    (evalRL G α w₂) (evalRL_mem_subconstituentAlgebra hconn α w₂)).eq

/-- **Terwilliger's balanced-word commutativity equivalence**: for a connected bipartite finite
simple graph `G` and base vertex `α`, every compressed subalgebra
$E_i^*(\alpha) T(G, \alpha) E_i^*(\alpha)$ ($0 \le i \le \mathrm{diam}(G)$) is commutative if and
only if any two balanced words in the raising and lowering matrices commute. -/
theorem comm_sandwich_iff_balanced_commute {G : SimpleGraph V} {α : V}
    (hconn : G.Connected) (hbip : G.IsBipartite) :
    (∀ i ≤ G.diam, ∀ s ∈ G.subconstituentAlgebra α, ∀ t ∈ G.subconstituentAlgebra α,
        Commute (G.subconstituentProj α i * s * G.subconstituentProj α i)
          (G.subconstituentProj α i * t * G.subconstituentProj α i)) ↔
      ∀ w₁ w₂ : FreeMonoid Bool, IsBalancedRL w₁ → IsBalancedRL w₂ →
        Commute (G.evalRL α w₁) (G.evalRL α w₂) := by
  constructor
  · intro hsand w₁ w₂ hw₁ hw₂
    rw [Commute, SemiconjBy, evalRL_mul_evalRL_eq_sum_sandwich hconn hw₁ hw₂,
      evalRL_mul_evalRL_eq_sum_sandwich hconn hw₂ hw₁]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact (hsand i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      (evalRL G α w₁) (evalRL_mem_subconstituentAlgebra hconn α w₁)
      (evalRL G α w₂) (evalRL_mem_subconstituentAlgebra hconn α w₂)).eq
  · intro hbal i _ s hs t ht; rw [Commute, SemiconjBy]
    refine Submodule.span_induction
      (p := fun A _ ↦ A * (subconstituentProj G α i * t * subconstituentProj G α i) =
        (subconstituentProj G α i * t * subconstituentProj G α i) * A) ?_ (by simp)
      (fun _ _ _ _ hA hB ↦ by rw [Matrix.add_mul, Matrix.mul_add, hA, hB])
      (fun c _ _ hA ↦ by rw [Matrix.smul_mul, Matrix.mul_smul, hA])
      (sandwich_mem_balanced_span hconn hbip α i hs)
    rintro M ⟨w₁, hw₁, rfl⟩
    refine Submodule.span_induction
      (p := fun B _ ↦ (evalRL G α w₁ * subconstituentProj G α i) * B =
        B * (evalRL G α w₁ * subconstituentProj G α i)) ?_ (by simp)
      (fun _ _ _ _ hA hB ↦ by rw [Matrix.mul_add, Matrix.add_mul, hA, hB])
      (fun c _ _ hA ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, hA])
      (sandwich_mem_balanced_span hconn hbip α i ht)
    rintro N ⟨w₂, hw₂, rfl⟩
    have hc₁ := (evalRL_comm_subconstituentProj_of_balanced G α hw₁ i).eq
    have hc₂ := (evalRL_comm_subconstituentProj_of_balanced G α hw₂ i).eq
    calc (evalRL G α w₁ * subconstituentProj G α i) *
          (evalRL G α w₂ * subconstituentProj G α i)
        = evalRL G α w₁ * (subconstituentProj G α i *
            (evalRL G α w₂ * subconstituentProj G α i)) := by simp only [Matrix.mul_assoc]
      _ = evalRL G α w₁ * (evalRL G α w₂ * subconstituentProj G α i *
            subconstituentProj G α i) := by
          rw [← Matrix.mul_assoc (subconstituentProj G α i), ← hc₂]
      _ = (evalRL G α w₁ * evalRL G α w₂) *
            (subconstituentProj G α i * subconstituentProj G α i) := by
          simp only [Matrix.mul_assoc]
      _ = (evalRL G α w₂ * evalRL G α w₁) *
            (subconstituentProj G α i * subconstituentProj G α i) := by
          rw [(hbal w₁ w₂ hw₁ hw₂).eq]
      _ = evalRL G α w₂ * (subconstituentProj G α i * evalRL G α w₁ *
            subconstituentProj G α i) := by
          rw [Matrix.mul_assoc (evalRL G α w₂), ← Matrix.mul_assoc (evalRL G α w₁), hc₁]
      _ = (evalRL G α w₂ * subconstituentProj G α i) *
            (evalRL G α w₁ * subconstituentProj G α i) := by
          simp only [Matrix.mul_assoc]

/-- **Terwilliger's thinness equivalence**: a connected bipartite finite simple graph `G` is thin
at base vertex `α` if and only if any two balanced words in the raising and lowering matrices
commute. -/
theorem isThinAt_iff_balanced_commute {G : SimpleGraph V} {α : V}
    (hconn : G.Connected) (hbip : G.IsBipartite) :
    G.IsThinAt α ↔
      ∀ w₁ w₂ : FreeMonoid Bool, IsBalancedRL w₁ → IsBalancedRL w₂ →
        Commute (G.evalRL α w₁) (G.evalRL α w₂) :=
  (isThinAt_iff_comm_sandwich hconn).trans (comm_sandwich_iff_balanced_commute hconn hbip)

end SandwichAndBalanced

end TerwilligerEquivalence

end SimpleGraph
