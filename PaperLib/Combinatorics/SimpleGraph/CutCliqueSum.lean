module

public import PaperLib.Combinatorics.SimpleGraph.CutIdeal

/-!
# Clique-Sum Theorem for Cut Ideals and Applications to Trees and Ring Graphs

This module proves the clique-sum theorem for cut ideals of simple graphs along cliques of
cardinality `1` or `2` (Sturmfels–Sullivant 2008, Theorem 2.1; Nagel–Petrović 2009, Theorem 6.2)
and deduces quadratic Gröbner bases for the cut ideals of all finite trees and (conditional on
cycles `C_n`, `n ≥ 3`) all ring graphs:

1. **Clique-sum theorem along `K₁` or `K₂`**:
   Using Sullivant's codimension-zero toric fiber product theorem
   (`MonomialOrder.hasQuadraticGroebnerBasis_toricIdeal_fiberProdConfig`), if `A` and `B` have
   rooted height-1 cut ideals admitting quadratic Gröbner bases, then their gluing
   `SimpleGraph.glue φ` along a clique of cardinality `1` or `2` admits a quadratic Gröbner basis
   for both its rooted height-1 cut ideal and its full cut ideal.
2. **Trees and ring graphs**:
   Since isolated vertices (`K₁`) and single edges (`K₂`) have trivial (`⊥`) rooted height-1 cut
   ideals, induction on the ring-graph inductive structure yields quadratic Gröbner bases for all
   finite trees and, assuming every cycle `C_n` (`n ≥ 3`) has a quadratic Gröbner basis, for all
   ring graphs.

## Main declarations

* `SimpleGraph.hasQuadraticGroebnerBasis_rootedHeightOneCutIdeal_glue_of_clique`.
* `SimpleGraph.hasQuadraticGroebnerBasis_cutIdeal_glue_of_clique`.
* `SimpleGraph.hasQuadraticGroebnerBasis_cutIdeal_of_isRingGraph`.
* `SimpleGraph.hasQuadraticGroebnerBasis_cutIdeal_of_isTree`.

## References

* B. Sturmfels and S. Sullivant, *Toric geometry of cuts and splits*, Michigan Math. J. 57
  (2008), 689–709, Theorem 2.1.
* U. Nagel and S. Petrović, *Properties of cut ideals associated to ring graphs*, J. Commut.
  Algebra 1 (2009), no. 3, 547–565, Corollary 4.3 and Theorem 6.2.
* Hidefumi Ohsugi, *Quadratic Gröbner bases for cut ideals of cycles and ring graphs*,
  arXiv:2609.11512 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MvPolynomial TauCeti
open scoped MonomialOrder

namespace SimpleGraph

universe u

section CliqueSum

private theorem toricIdeal_rootedCutExponent_label
    {K W ι : Type*} [CommRing K] {G' : SimpleGraph W} [Fintype G'.edgeSet]
    (r₀ : W) (T : Set W) (hr₀ : r₀ ∈ T) (hTclique : G'.IsClique T)
    (hTcard : T.ncard = 1 ∨ T.ncard = 2) (lbl : RootedPartition W r₀ → (ι → Bool))
    (hlbl_det : ∀ x : ι, ∃ t ∈ T, ∀ f : RootedPartition W r₀, lbl f x = f.val t) :
    TauCeti.toricIdeal K (fun f : RootedPartition W r₀ ↦
      (G'.rootedCutExponent r₀ f, Finsupp.single (lbl f) 1)) =
    G'.rootedHeightOneCutIdeal K r₀ := by
  classical
  let C := ι → Bool
  let cfgL := fun f : RootedPartition W r₀ ↦ (G'.rootedCutExponent r₀ f, Finsupp.single (lbl f) 1)
  let cfg0 := fun f : RootedPartition W r₀ ↦ (G'.rootedCutExponent r₀ f, Finsupp.single () 1)
  rw [toricIdeal_eq_span, rootedHeightOneCutIdeal_def, toricIdeal_eq_span]
  congr 1; ext p; simp only [Set.mem_ofPred_eq]
  have hunit : ∀ w : RootedPartition W r₀ →₀ ℕ,
      (Finsupp.linearCombination ℕ cfg0 w).2 () = w.sum (fun _ k ↦ k) := by
    intro w; induction w using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy =>
      simp only [map_add, Prod.snd_add, add_apply]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ihx, ihy]
    | single f k => simp [cfg0, Finsupp.linearCombination_single]
  have hfst_eq : ∀ w : RootedPartition W r₀ →₀ ℕ,
      (Finsupp.linearCombination ℕ cfgL w).1 = (Finsupp.linearCombination ℕ cfg0 w).1 := by
    intro w; induction w using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => simp [map_add, ihx, ihy]
    | single f k => simp [cfgL, cfg0, Finsupp.linearCombination_single]
  constructor
  · rintro ⟨u, v, huv, rfl⟩; refine ⟨u, v, ?_, rfl⟩
    have hcut := (hfst_eq u).symm.trans ((congrArg Prod.fst huv).trans (hfst_eq v))
    have hc := congrArg Prod.snd huv
    have hdeg_eq : u.sum (fun _ k ↦ k) = v.sum (fun _ k ↦ k) := by
      have hsum : ∀ w : RootedPartition W r₀ →₀ ℕ,
          (Finsupp.linearCombination ℕ cfgL w).2.sum (fun _ k ↦ k) = w.sum (fun _ k ↦ k) := by
        intro w; induction w using Finsupp.induction_linear with
        | zero => simp
        | add x y ihx ihy =>
          simp only [map_add, Prod.snd_add]
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ihx, ihy]
        | single f k => simp [cfgL, Finsupp.linearCombination_single]
      rw [← hsum u, ← hsum v, hc]
    exact Prod.ext hcut (Finsupp.ext fun _ ↦ by rw [hunit u, hunit v, hdeg_eq])
  · rintro ⟨u, v, huv, rfl⟩; refine ⟨u, v, ?_, rfl⟩
    have hcut := (hfst_eq u).trans ((congrArg Prod.fst huv).trans (hfst_eq v).symm)
    have hdeg := congrArg (fun x ↦ x.2 ()) huv
    rw [hunit u, hunit v] at hdeg
    refine Prod.ext hcut (Finsupp.ext fun _ ↦ ?_)
    rcases hTcard with h1 | h2
    · obtain ⟨t', ht'⟩ := Set.ncard_eq_one.mp h1
      have ht'₀ : t' = r₀ := by
        have hmem : r₀ ∈ ({t'} : Set W) := by rwa [← ht']
        exact (Set.mem_singleton_iff.mp hmem).symm
      rw [ht'₀] at ht'
      have hc_const : ∀ f : RootedPartition W r₀, lbl f = fun _ ↦ false := by
        intro f; ext x; obtain ⟨t, ht, htx⟩ := hlbl_det x; rw [ht'] at ht
        rw [htx f, Set.mem_singleton_iff.mp ht]; exact f.property
      have hsum_c : ∀ w : RootedPartition W r₀ →₀ ℕ,
          (Finsupp.linearCombination ℕ cfgL w).2 =
            Finsupp.single (fun _ : ι ↦ false) (w.sum fun _ k ↦ k) := by
        intro w; induction w using Finsupp.induction_linear with
        | zero => simp
        | add x y ihx ihy =>
          simp only [map_add, Prod.snd_add]
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ihx, ihy,
            Finsupp.single_add]
        | single f k =>
          simp only [cfgL, Finsupp.linearCombination_single, Prod.smul_snd, Finsupp.smul_single,
            smul_eq_mul, mul_one, Finsupp.sum_single_index, hc_const]
      rw [hsum_c u, hsum_c v, hdeg]
    · obtain ⟨x, y, hxy, htxy⟩ := Set.ncard_eq_two.mp h2
      have hr₀_mem : r₀ ∈ ({x, y} : Set W) := by rwa [← htxy]
      have hex_r₁ : ∃ r₁ ∈ T, r₁ ≠ r₀ := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr₀_mem
        rcases hr₀_mem with rfl | rfl
        · exact ⟨y, by rw [htxy]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _), hxy.symm⟩
        · exact ⟨x, by rw [htxy]; exact Set.mem_insert _ _, hxy⟩
      obtain ⟨r₁, hr₁, hr₁₀⟩ := hex_r₁
      let e₀ : G'.edgeSet := ⟨s(r₀, r₁), hTclique hr₀ hr₁ hr₁₀.symm⟩
      let cFalse : C := fun _ ↦ false
      let cTrue : C := fun z ↦ if (hlbl_det z).choose = r₁ then true else false
      have hc_cases : ∀ f : RootedPartition W r₀,
          (f.val r₁ = false ∧ lbl f = cFalse ∧ (cfg0 f).1 e₀ = 0) ∨
          (f.val r₁ = true ∧ lbl f = cTrue ∧ (cfg0 f).1 e₀ = 1) := by
        intro f; cases hf1 : f.val r₁
        · left; refine ⟨rfl, ?_, ?_⟩
          · ext z; obtain ⟨_, hfz⟩ := (hlbl_det z).choose_spec; rw [hfz f]
            have hzxy : (hlbl_det z).choose ∈ ({x, y} : Set W) := by rwa [← htxy]
            have hr₀xy : r₀ ∈ ({x, y} : Set W) := by rwa [← htxy]
            have hr₁xy : r₁ ∈ ({x, y} : Set W) := by rwa [← htxy]
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzxy hr₀xy hr₁xy
            dsimp [cFalse]
            rcases hzxy with h0 | h0 <;> rcases hr₀xy with h1 | h1 <;> rcases hr₁xy with h2 | h2
            all_goals first
              | exact absurd (h2.trans h1.symm) hr₁₀
              | rw [h0, ← h1]; exact f.property
              | rw [h0, ← h2]; exact hf1
          · change edgeCutIndicator s(r₀, r₁) f.val = 0
            simp only [edgeCutIndicator_mk, f.property, hf1]; rfl
        · right; refine ⟨rfl, ?_, ?_⟩
          · ext z; obtain ⟨_, hfz⟩ := (hlbl_det z).choose_spec; rw [hfz f]
            dsimp [cTrue]; split_ifs with h
            · rw [h]; exact hf1
            · have hzxy : (hlbl_det z).choose ∈ ({x, y} : Set W) := by rwa [← htxy]
              have hr₀xy : r₀ ∈ ({x, y} : Set W) := by rwa [← htxy]
              have hr₁xy : r₁ ∈ ({x, y} : Set W) := by rwa [← htxy]
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzxy hr₀xy hr₁xy
              rcases hzxy with h0 | h0 <;> rcases hr₀xy with h1 | h1 <;> rcases hr₁xy with h2 | h2
              all_goals first
                | exact absurd (h2.trans h1.symm) hr₁₀
                | exact absurd (h0.trans h2.symm) h
                | (rw [h0, ← h1]; exact f.property)
          · change edgeCutIndicator s(r₀, r₁) f.val = 1
            rw [edgeCutIndicator_mk, f.property, hf1, ite_eq_right (fun h ↦ Bool.false_ne_true h)]
      have hle_e₀ : ∀ w : RootedPartition W r₀ →₀ ℕ,
          (Finsupp.linearCombination ℕ cfg0 w).1 e₀ ≤ w.sum (fun _ k ↦ k) := by
        intro w; induction w using Finsupp.induction_linear with
        | zero => simp
        | add a b iha ihb =>
          simp only [map_add, Prod.fst_add, add_apply]
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; omega
        | single f k =>
          simp only [Finsupp.linearCombination_single, Prod.smul_fst, smul_apply,
            smul_eq_mul, Finsupp.sum_single_index]
          rcases hc_cases f with ⟨_, _, he⟩ | ⟨_, _, he⟩ <;> simp [he]
      have hdecomp : ∀ w : RootedPartition W r₀ →₀ ℕ,
          (Finsupp.linearCombination ℕ cfgL w).2 =
            Finsupp.single cTrue ((Finsupp.linearCombination ℕ cfg0 w).1 e₀) +
            Finsupp.single cFalse (w.sum (fun _ k ↦ k) -
              (Finsupp.linearCombination ℕ cfg0 w).1 e₀) := by
        intro w; induction w using Finsupp.induction_linear with
        | zero => simp
        | add a b iha ihb =>
          have hlea := hle_e₀ a; have hleb := hle_e₀ b
          simp only [map_add, Prod.snd_add, Prod.fst_add, add_apply]
          rw [iha, ihb, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
          have hsub : a.sum (fun _ k ↦ k) + b.sum (fun _ k ↦ k) -
              ((Finsupp.linearCombination ℕ cfg0 a).1 e₀ +
                (Finsupp.linearCombination ℕ cfg0 b).1 e₀) =
              (a.sum (fun _ k ↦ k) - (Finsupp.linearCombination ℕ cfg0 a).1 e₀) +
              (b.sum (fun _ k ↦ k) - (Finsupp.linearCombination ℕ cfg0 b).1 e₀) := by omega
          rw [hsub, Finsupp.single_add, Finsupp.single_add]; abel
        | single f k =>
          simp only [cfgL, Finsupp.linearCombination_single, Prod.smul_snd, Prod.smul_fst,
            smul_apply, smul_eq_mul, Finsupp.sum_single_index, Finsupp.smul_single]
          rcases hc_cases f with ⟨_, hcf, he0⟩ | ⟨_, hct, he1⟩
          · simp [hcf, he0]
          · simp [hct, he1]
      have hcut_e₀ : (Finsupp.linearCombination ℕ cfg0 u).1 e₀ =
          (Finsupp.linearCombination ℕ cfg0 v).1 e₀ := by
        rw [← hfst_eq u, ← hfst_eq v, DFunLike.congr_fun hcut e₀]
      rw [hdecomp u, hdecomp v, hdeg, hcut_e₀]

private theorem glue_adj_inl_inr_iff_inl {V₁ V₂ : Type*}
    {A : SimpleGraph V₁} {B : SimpleGraph V₂} {S₁ : Set V₁} {S₂ : Set V₂}
    (φ : A.induce S₁ ≃g B.induce S₂) (a : V₁) (b : V₂) :
    (SimpleGraph.glue φ).Adj (gluingInl φ a) (gluingInr φ b) ↔
      (∃ a' : V₁, gluingInl φ a' = gluingInr φ b ∧ A.Adj a a') ∨
      (∃ b' : V₂, gluingInr φ b' = gluingInl φ a ∧ B.Adj b' b) := by
  constructor
  · rintro (⟨c₁, c₂, hc₁, hc₂, hadjA⟩ | ⟨d₁, d₂, hd₁, hd₂, hadjB⟩)
    · left; refine ⟨c₂, hc₂, ?_⟩; rwa [← gluingInl_injective φ hc₁]
    · right; refine ⟨d₁, hd₁, ?_⟩; rwa [← gluingInr_injective φ hd₂]
  · rintro (⟨a', ha', hadjA⟩ | ⟨b', hb', hadjB⟩)
    · left; exact ⟨a, a', rfl, ha', hadjA⟩
    · right; exact ⟨b', b, hb', rfl, hadjB⟩

private noncomputable def gluingFiberProdEquiv
    {V₁ V₂ : Type*} {A : SimpleGraph V₁} {B : SimpleGraph V₂}
    {S₁ : Set V₁} {S₂ : Set V₂} (φ : A.induce S₁ ≃g B.induce S₂) (s₀ : V₁) (hs₀ : s₀ ∈ S₁) :
    RootedPartition (GluingVertex φ) (gluingInl φ s₀) ≃
      TauCeti.FiberProdIdx
        (fun f : RootedPartition V₁ s₀ ↦ fun x : S₁ ↦ f.val x.val)
        (fun g : RootedPartition V₂ (φ ⟨s₀, hs₀⟩).val ↦ fun x : S₁ ↦ g.val (φ x).val) where
  toFun h :=
    ⟨(⟨fun x ↦ h.val (gluingInl φ x), h.property⟩,
      ⟨fun y ↦ h.val (gluingInr φ y), by
        change h.val (gluingInr φ (φ ⟨s₀, hs₀⟩).val) = false
        rw [← gluingInl_apply_eq_gluingInr φ ⟨s₀, hs₀⟩]; exact h.property⟩),
      by ext x; exact congrArg h.val (gluingInl_apply_eq_gluingInr φ x)⟩
  invFun p :=
    ⟨Quotient.lift (Sum.elim p.val.1.val p.val.2.val) (by
      rintro (x | y) (x' | y') hrel
      · simp only [gluingSetoid_inl_inl] at hrel; rw [hrel]
      · obtain ⟨hx, hy, hφ⟩ := hrel
        have h1 := congrFun p.property ⟨x, hx⟩; dsimp only at h1; rw [hφ] at h1; exact h1
      · obtain ⟨hx, hy, hφ⟩ := hrel
        have h1 := congrFun p.property ⟨x', hx⟩; dsimp only at h1; rw [hφ] at h1; exact h1.symm
      · simp only [gluingSetoid_inr_inr] at hrel; rw [hrel]), p.val.1.property⟩
  left_inv h := Subtype.ext (funext fun z ↦ Quotient.inductionOn z fun x ↦ by
    rcases x with x | y <;> rfl)
  right_inv p := Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))

private def gluingInlEdge {V₁ V₂ : Type*} {A : SimpleGraph V₁} {B : SimpleGraph V₂}
    {S₁ : Set V₁} {S₂ : Set V₂} (φ : A.induce S₁ ≃g B.induce S₂) (e : A.edgeSet) :
    (SimpleGraph.glue φ).edgeSet :=
  ⟨Sym2.map (gluingInl φ) e.val, by
    obtain ⟨e_val, he⟩ := e
    induction e_val using Sym2.ind with | _ x y => exact (glue_adj_inl_inl φ x y).mpr he⟩

private def gluingInrEdge {V₁ V₂ : Type*} {A : SimpleGraph V₁} {B : SimpleGraph V₂}
    {S₁ : Set V₁} {S₂ : Set V₂} (φ : A.induce S₁ ≃g B.induce S₂) (e : B.edgeSet) :
    (SimpleGraph.glue φ).edgeSet :=
  ⟨Sym2.map (gluingInr φ) e.val, by
    obtain ⟨e_val, he⟩ := e
    induction e_val using Sym2.ind with | _ x y => exact (glue_adj_inr_inr φ x y).mpr he⟩

private lemma gluing_hunit {V₁ V₂ : Type*} {A : SimpleGraph V₁} {B : SimpleGraph V₂}
    {S₁ : Set V₁} {S₂ : Set V₂} (φ : A.induce S₁ ≃g B.induce S₂)
    [Fintype (SimpleGraph.glue φ).edgeSet] (v₀ : GluingVertex φ)
    (w : RootedPartition (GluingVertex φ) v₀ →₀ ℕ) :
    (Finsupp.linearCombination ℕ
      (fun h ↦ ((SimpleGraph.glue φ).rootedCutExponent v₀ h, Finsupp.single () 1)) w).2 () =
      w.sum (fun _ k ↦ k) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy =>
    simp only [map_add, Prod.snd_add, add_apply]
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ihx, ihy]
  | single h k => simp [Finsupp.linearCombination_single]

private noncomputable def gluingCfg₁ {V₁ : Type*} (A : SimpleGraph V₁) [Fintype A.edgeSet]
    (S₁ : Set V₁) (s₀ : V₁) (f : RootedPartition V₁ s₀) :
    (A.edgeSet →₀ ℕ) × ((S₁ → Bool) →₀ ℕ) :=
  (A.rootedCutExponent s₀ f, Finsupp.single (fun x : S₁ ↦ f.val x.val) 1)

private noncomputable def gluingCfg₂ {V₁ V₂ : Type*} {A : SimpleGraph V₁} {B : SimpleGraph V₂}
    [Fintype B.edgeSet] {S₁ : Set V₁} {S₂ : Set V₂} (φ : A.induce S₁ ≃g B.induce S₂)
    (s₀ : V₁) (hs₀ : s₀ ∈ S₁) (g : RootedPartition V₂ (φ ⟨s₀, hs₀⟩).val) :
    (B.edgeSet →₀ ℕ) × ((S₁ → Bool) →₀ ℕ) :=
  (B.rootedCutExponent (φ ⟨s₀, hs₀⟩).val g, Finsupp.single (fun x : S₁ ↦ g.val (φ x).val) 1)

private noncomputable def gluingFiberProdCfg {V₁ V₂ : Type*}
    {A : SimpleGraph V₁} {B : SimpleGraph V₂} {S₁ : Set V₁} {S₂ : Set V₂}
    (φ : A.induce S₁ ≃g B.induce S₂) [Fintype A.edgeSet] [Fintype B.edgeSet]
    (s₀ : V₁) (hs₀ : s₀ ∈ S₁) :
    RootedPartition (GluingVertex φ) (gluingInl φ s₀) →
      ((A.edgeSet →₀ ℕ) × ((S₁ → Bool) →₀ ℕ)) × ((B.edgeSet →₀ ℕ) × ((S₁ → Bool) →₀ ℕ)) :=
  (TauCeti.fiberProdConfig (gluingCfg₁ A S₁ s₀) (gluingCfg₂ φ s₀ hs₀)
    (fun f x ↦ f.val x.val) (fun g x ↦ g.val (φ x).val)) ∘ gluingFiberProdEquiv φ s₀ hs₀

private lemma gluing_hsub_inl {V₁ V₂ : Type*} {A : SimpleGraph V₁} {B : SimpleGraph V₂}
    {S₁ : Set V₁} {S₂ : Set V₂} (φ : A.induce S₁ ≃g B.induce S₂)
    [Fintype A.edgeSet] [Fintype B.edgeSet] [Fintype (SimpleGraph.glue φ).edgeSet]
    (s₀ : V₁) (hs₀ : s₀ ∈ S₁) (eA : A.edgeSet)
    (w : RootedPartition (GluingVertex φ) (gluingInl φ s₀) →₀ ℕ) :
    (Finsupp.linearCombination ℕ
      (fun h ↦ ((SimpleGraph.glue φ).rootedCutExponent (gluingInl φ s₀) h, Finsupp.single () 1))
      w).1 (gluingInlEdge φ eA) =
    (Finsupp.linearCombination ℕ (gluingFiberProdCfg φ s₀ hs₀) w).1.1 eA := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => simp [map_add, ihx, ihy]
  | single h k =>
    simp only [gluingFiberProdCfg, gluingCfg₁, Function.comp_apply,
      Finsupp.linearCombination_single, TauCeti.fiberProdConfig_def, Prod.smul_fst,
      smul_apply, smul_eq_mul]
    congr 1; obtain ⟨e_val, he⟩ := eA; induction e_val using Sym2.ind with | _ x y => rfl

private lemma gluing_hsub_inr {V₁ V₂ : Type*} {A : SimpleGraph V₁} {B : SimpleGraph V₂}
    {S₁ : Set V₁} {S₂ : Set V₂} (φ : A.induce S₁ ≃g B.induce S₂)
    [Fintype A.edgeSet] [Fintype B.edgeSet] [Fintype (SimpleGraph.glue φ).edgeSet]
    (s₀ : V₁) (hs₀ : s₀ ∈ S₁) (eB : B.edgeSet)
    (w : RootedPartition (GluingVertex φ) (gluingInl φ s₀) →₀ ℕ) :
    (Finsupp.linearCombination ℕ
      (fun h ↦ ((SimpleGraph.glue φ).rootedCutExponent (gluingInl φ s₀) h, Finsupp.single () 1))
      w).1 (gluingInrEdge φ eB) =
    (Finsupp.linearCombination ℕ (gluingFiberProdCfg φ s₀ hs₀) w).2.1 eB := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => simp [map_add, ihx, ihy]
  | single h k =>
    simp only [gluingFiberProdCfg, gluingCfg₂, Function.comp_apply,
      Finsupp.linearCombination_single, TauCeti.fiberProdConfig_def, Prod.smul_fst,
      smul_apply, smul_eq_mul]
    congr 1; obtain ⟨e_val, he⟩ := eB; induction e_val using Sym2.ind with | _ x y => rfl

private theorem toricIdeal_gluing_le_rootedHeightOneCutIdeal
    {V₁ V₂ : Type*} {A : SimpleGraph V₁} {B : SimpleGraph V₂} {S₁ : Set V₁} {S₂ : Set V₂}
    (φ : A.induce S₁ ≃g B.induce S₂) [Fintype A.edgeSet] [Fintype B.edgeSet]
    [Fintype (SimpleGraph.glue φ).edgeSet] (K : Type*) [Field K] (s₀ : V₁) (hs₀ : s₀ ∈ S₁) :
    TauCeti.toricIdeal K (gluingFiberProdCfg φ s₀ hs₀) ≤
      (SimpleGraph.glue φ).rootedHeightOneCutIdeal K (gluingInl φ s₀) := by
  classical
  let v₀ : GluingVertex φ := gluingInl φ s₀
  have hsum_c : ∀ w : RootedPartition (GluingVertex φ) v₀ →₀ ℕ,
      (Finsupp.linearCombination ℕ (gluingFiberProdCfg φ s₀ hs₀) w).2.2.sum (fun _ k ↦ k) =
        w.sum (fun _ k ↦ k) := by
    intro w; induction w using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy =>
      simp only [map_add, Prod.snd_add]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ihx, ihy]
    | single h k =>
      simp [gluingFiberProdCfg, gluingCfg₂, TauCeti.fiberProdConfig_def,
        Finsupp.linearCombination_single]
  rw [toricIdeal_eq_span, rootedHeightOneCutIdeal_def, toricIdeal_eq_span, Ideal.span_le]
  rintro _ ⟨u, v, huv, rfl⟩
  apply Ideal.subset_span; refine ⟨u, v, ?_, rfl⟩
  have h1 := congrArg Prod.fst huv
  have h2 := congrArg (fun x ↦ x.2.1) huv
  have h3 := congrArg (fun x ↦ x.2.2) huv
  let gCfg := fun S : RootedPartition (GluingVertex φ) v₀ ↦
    ((SimpleGraph.glue φ).rootedCutExponent v₀ S, Finsupp.single () 1)
  refine Prod.ext (Finsupp.ext fun e ↦ ?_) (Finsupp.ext fun _ ↦ ?_)
  · obtain ⟨e_val, he⟩ := e
    induction e_val using Sym2.ind with
    | _ z₁ z₂ =>
      refine Quotient.inductionOn₂ z₁ z₂ (fun x₁ x₂ hadj ↦ ?_) he
      have step_inl (a a' : V₁) (hA' : A.Adj a a') :
          (Finsupp.linearCombination ℕ gCfg u).1
            ⟨s(gluingInl φ a, gluingInl φ a'), (glue_adj_inl_inl φ a a').mpr hA'⟩ =
          (Finsupp.linearCombination ℕ gCfg v).1
            ⟨s(gluingInl φ a, gluingInl φ a'), (glue_adj_inl_inl φ a a').mpr hA'⟩ :=
        (gluing_hsub_inl φ s₀ hs₀ ⟨s(a, a'), hA'⟩ u).trans
          ((DFunLike.congr_fun (congrArg Prod.fst h1) ⟨s(a, a'), hA'⟩).trans
            (gluing_hsub_inl φ s₀ hs₀ ⟨s(a, a'), hA'⟩ v).symm)
      have step_inr (b b' : V₂) (hB' : B.Adj b b') :
          (Finsupp.linearCombination ℕ gCfg u).1
            ⟨s(gluingInr φ b, gluingInr φ b'), (glue_adj_inr_inr φ b b').mpr hB'⟩ =
          (Finsupp.linearCombination ℕ gCfg v).1
            ⟨s(gluingInr φ b, gluingInr φ b'), (glue_adj_inr_inr φ b b').mpr hB'⟩ :=
        (gluing_hsub_inr φ s₀ hs₀ ⟨s(b, b'), hB'⟩ u).trans
          ((DFunLike.congr_fun h2 ⟨s(b, b'), hB'⟩).trans
            (gluing_hsub_inr φ s₀ hs₀ ⟨s(b, b'), hB'⟩ v).symm)
      rcases x₁ with a | b <;> rcases x₂ with a' | b'
      · exact step_inl a a' ((glue_adj_inl_inl φ a a').mp hadj)
      · rcases (glue_adj_inl_inr_iff_inl φ a b').mp hadj with ⟨a', ha', hA'⟩ | ⟨b, hb, hB'⟩
        · have hsub : (⟨s(⟦Sum.inl a⟧, ⟦Sum.inr b'⟧), hadj⟩ : (SimpleGraph.glue φ).edgeSet) =
              ⟨s(gluingInl φ a, gluingInl φ a'), (glue_adj_inl_inl φ a a').mpr hA'⟩ :=
            Subtype.ext (congrArg (Sym2.mk _) ha'.symm)
          rw [hsub]; exact step_inl a a' hA'
        · have hsub : (⟨s(⟦Sum.inl a⟧, ⟦Sum.inr b'⟧), hadj⟩ : (SimpleGraph.glue φ).edgeSet) =
              ⟨s(gluingInr φ b, gluingInr φ b'), (glue_adj_inr_inr φ b b').mpr hB'⟩ :=
            Subtype.ext (congrFun (congrArg Sym2.mk hb.symm) _)
          rw [hsub]; exact step_inr b b' hB'
      · have hadj' : (SimpleGraph.glue φ).Adj (gluingInl φ a') (gluingInr φ b) :=
          (hadj : (SimpleGraph.glue φ).Adj (gluingInr φ b) (gluingInl φ a')).symm
        have hsymm : (⟨s(⟦Sum.inr b⟧, ⟦Sum.inl a'⟧), hadj⟩ : (SimpleGraph.glue φ).edgeSet) =
            ⟨s(gluingInl φ a', gluingInr φ b), hadj'⟩ := Subtype.ext Sym2.eq_swap
        rw [hsymm]
        rcases (glue_adj_inl_inr_iff_inl φ a' b).mp hadj' with ⟨a, ha, hA'⟩ | ⟨b', hb', hB'⟩
        · have hsub : (⟨s(gluingInl φ a', gluingInr φ b), hadj'⟩ : (SimpleGraph.glue φ).edgeSet) =
              ⟨s(gluingInl φ a', gluingInl φ a), (glue_adj_inl_inl φ a' a).mpr hA'⟩ :=
            Subtype.ext (congrArg (Sym2.mk _) ha.symm)
          rw [hsub]; exact step_inl a' a hA'
        · have hsub : (⟨s(gluingInl φ a', gluingInr φ b), hadj'⟩ : (SimpleGraph.glue φ).edgeSet) =
              ⟨s(gluingInr φ b', gluingInr φ b), (glue_adj_inr_inr φ b' b).mpr hB'⟩ :=
            Subtype.ext (congrFun (congrArg Sym2.mk hb'.symm) _)
          rw [hsub]; exact step_inr b' b hB'
      · exact step_inr b b' ((glue_adj_inr_inr φ b b').mp hadj)
  · rw [gluing_hunit φ v₀ u, gluing_hunit φ v₀ v, ← hsum_c u, ← hsum_c v, h3]

private lemma gluing_hc_eq {V₁ V₂ : Type*}
    {A : SimpleGraph V₁} {B : SimpleGraph V₂} {S₁ : Set V₁} {S₂ : Set V₂}
    (φ : A.induce S₁ ≃g B.induce S₂) [Fintype A.edgeSet] [Fintype B.edgeSet]
    [Fintype (SimpleGraph.glue φ).edgeSet] (K : Type*) [Field K] (s₀ : V₁) (hs₀ : s₀ ∈ S₁)
    (htoric_a₁ : TauCeti.toricIdeal K (gluingCfg₁ A S₁ s₀) = A.rootedHeightOneCutIdeal K s₀)
    (u v : RootedPartition (GluingVertex φ) (gluingInl φ s₀) →₀ ℕ)
    (hcut : (Finsupp.linearCombination ℕ (fun S ↦
      ((SimpleGraph.glue φ).rootedCutExponent (gluingInl φ s₀) S, Finsupp.single () 1)) u).1 =
      (Finsupp.linearCombination ℕ (fun S ↦
      ((SimpleGraph.glue φ).rootedCutExponent (gluingInl φ s₀) S, Finsupp.single () 1)) v).1)
    (hdeg : u.sum (fun _ k ↦ k) = v.sum (fun _ k ↦ k)) :
    (Finsupp.linearCombination ℕ (gluingFiberProdCfg φ s₀ hs₀) u).2.2 =
      (Finsupp.linearCombination ℕ (gluingFiberProdCfg φ s₀ hs₀) v).2.2 := by
  classical
  let eIdx := gluingFiberProdEquiv φ s₀ hs₀
  let aCfg := fun f : RootedPartition V₁ s₀ ↦ (A.rootedCutExponent s₀ f, Finsupp.single () 1)
  let gCfg := fun h : RootedPartition (GluingVertex φ) (gluingInl φ s₀) ↦
    ((SimpleGraph.glue φ).rootedCutExponent (gluingInl φ s₀) h, Finsupp.single () 1)
  have hlc_eq : ∀ w : RootedPartition (GluingVertex φ) (gluingInl φ s₀) →₀ ℕ,
      (Finsupp.linearCombination ℕ (gluingFiberProdCfg φ s₀ hs₀) w).2.2 =
      (Finsupp.linearCombination ℕ (gluingCfg₁ A S₁ s₀)
        (w.mapDomain (fun h ↦ (eIdx h).val.1))).2 := by
    intro w; induction w using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => simp [Finsupp.mapDomain_add, map_add, ihx, ihy]
    | single h k =>
      simp only [gluingFiberProdCfg, gluingCfg₁, gluingCfg₂, Function.comp_apply,
        Finsupp.linearCombination_single, TauCeti.fiberProdConfig_def, Prod.smul_snd,
        Finsupp.mapDomain_single]
      exact congrArg (fun c ↦ k • Finsupp.single c 1) (eIdx h).property.symm
  rw [hlc_eq u, hlc_eq v]
  have hmem_a₁ : monomial (u.mapDomain (fun h ↦ (eIdx h).val.1)) (1 : K) -
      monomial (v.mapDomain (fun h ↦ (eIdx h).val.1)) 1 ∈ A.rootedHeightOneCutIdeal K s₀ := by
    rw [rootedHeightOneCutIdeal_def]; refine monomial_sub_monomial_mem_toricIdeal ?_
    refine Prod.ext (Finsupp.ext fun eA ↦ ?_) (Finsupp.ext fun _ ↦ ?_)
    · have h1 : ∀ w : RootedPartition (GluingVertex φ) (gluingInl φ s₀) →₀ ℕ,
          (Finsupp.linearCombination ℕ aCfg (w.mapDomain (fun h ↦ (eIdx h).val.1))).1 eA =
            (Finsupp.linearCombination ℕ gCfg w).1 (gluingInlEdge φ eA) := by
        intro w; induction w using Finsupp.induction_linear with
        | zero => simp
        | add x y ihx ihy =>
          simp only [Finsupp.mapDomain_add, map_add, Prod.fst_add, add_apply, ihx, ihy]
        | single h k =>
          simp only [aCfg, gCfg, Finsupp.mapDomain_single, Finsupp.linearCombination_single,
            Prod.smul_fst, smul_apply, smul_eq_mul]
          congr 1; obtain ⟨e_val, he⟩ := eA; induction e_val using Sym2.ind with | _ x y => rfl
      rw [h1 u, h1 v, DFunLike.congr_fun hcut (gluingInlEdge φ eA)]
    · have h2 : ∀ w : RootedPartition (GluingVertex φ) (gluingInl φ s₀) →₀ ℕ,
          (Finsupp.linearCombination ℕ aCfg (w.mapDomain (fun h ↦ (eIdx h).val.1))).2 () =
            w.sum (fun _ k ↦ k) := by
        intro w; induction w using Finsupp.induction_linear with
        | zero => simp
        | add x y ihx ihy =>
          simp only [Finsupp.mapDomain_add, map_add, Prod.snd_add, add_apply]
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ihx, ihy]
        | single h k => simp [aCfg, Finsupp.mapDomain_single, Finsupp.linearCombination_single]
      rw [h2 u, h2 v, hdeg]
  rw [← htoric_a₁, monomial_sub_monomial_mem_toricIdeal_iff] at hmem_a₁
  exact congrArg Prod.snd hmem_a₁

private lemma gluingFiberProdCfg_fst_snd_eq {V₁ V₂ : Type*}
    {A : SimpleGraph V₁} {B : SimpleGraph V₂} {S₁ : Set V₁} {S₂ : Set V₂}
    (φ : A.induce S₁ ≃g B.induce S₂) [Fintype A.edgeSet] [Fintype B.edgeSet]
    (s₀ : V₁) (hs₀ : s₀ ∈ S₁) (w : RootedPartition (GluingVertex φ) (gluingInl φ s₀) →₀ ℕ) :
    (Finsupp.linearCombination ℕ (gluingFiberProdCfg φ s₀ hs₀) w).1.2 =
      (Finsupp.linearCombination ℕ (gluingFiberProdCfg φ s₀ hs₀) w).2.2 := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => simp [map_add, ihx, ihy]
  | single h k =>
    simp only [gluingFiberProdCfg, gluingCfg₁, gluingCfg₂, Function.comp_apply,
      TauCeti.fiberProdConfig_def, Finsupp.linearCombination_single, Prod.smul_fst, Prod.smul_snd]
    exact congrArg (fun c ↦ k • Finsupp.single c 1) (gluingFiberProdEquiv φ s₀ hs₀ h).property

private theorem rootedHeightOneCutIdeal_glue_le_toricIdeal
    {V₁ V₂ : Type*} {A : SimpleGraph V₁} {B : SimpleGraph V₂} {S₁ : Set V₁} {S₂ : Set V₂}
    (φ : A.induce S₁ ≃g B.induce S₂) [Fintype A.edgeSet] [Fintype B.edgeSet]
    [Fintype (SimpleGraph.glue φ).edgeSet] (K : Type*) [Field K] (s₀ : V₁) (hs₀ : s₀ ∈ S₁)
    (htoric_a₁ : TauCeti.toricIdeal K (gluingCfg₁ A S₁ s₀) = A.rootedHeightOneCutIdeal K s₀) :
    (SimpleGraph.glue φ).rootedHeightOneCutIdeal K (gluingInl φ s₀) ≤
      TauCeti.toricIdeal K (gluingFiberProdCfg φ s₀ hs₀) := by
  classical
  rw [rootedHeightOneCutIdeal_def, toricIdeal_eq_span, toricIdeal_eq_span, Ideal.span_le]
  rintro _ ⟨u, v, huv, rfl⟩
  apply Ideal.subset_span; refine ⟨u, v, ?_, rfl⟩
  have hcut := congrArg Prod.fst huv
  have hdeg := congrArg (fun x ↦ x.2 ()) huv
  rw [gluing_hunit φ (gluingInl φ s₀) u, gluing_hunit φ (gluingInl φ s₀) v] at hdeg
  have hc_eq := gluing_hc_eq φ K s₀ hs₀ htoric_a₁ u v hcut hdeg
  refine Prod.ext (Prod.ext (Finsupp.ext fun eA ↦ ?_) ?_) (Prod.ext (Finsupp.ext fun eB ↦ ?_) hc_eq)
  · rw [← gluing_hsub_inl φ s₀ hs₀ eA u, ← gluing_hsub_inl φ s₀ hs₀ eA v,
      DFunLike.congr_fun hcut (gluingInlEdge φ eA)]
  · exact (gluingFiberProdCfg_fst_snd_eq φ s₀ hs₀ u).trans
      (hc_eq.trans (gluingFiberProdCfg_fst_snd_eq φ s₀ hs₀ v).symm)
  · rw [← gluing_hsub_inr φ s₀ hs₀ eB u, ← gluing_hsub_inr φ s₀ hs₀ eB v,
      DFunLike.congr_fun hcut (gluingInrEdge φ eB)]

private lemma hasQuadraticGroebnerBasis_congr {K σ : Type*} [Field K]
    {I J : Ideal (MvPolynomial σ K)} (h : I = J)
    (hI : MonomialOrder.HasQuadraticGroebnerBasis K I) :
    MonomialOrder.HasQuadraticGroebnerBasis K J := by subst h; exact hI

private theorem hasQuadraticGroebnerBasis_gluingFiberProdCfg
    {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {A : SimpleGraph V₁} {B : SimpleGraph V₂} {S₁ : Set V₁} {S₂ : Set V₂}
    (φ : A.induce S₁ ≃g B.induce S₂) [Fintype A.edgeSet] [Fintype B.edgeSet]
    (K : Type*) [Field K] (s₀ : V₁) (hs₀ : s₀ ∈ S₁)
    (hA₁ : MonomialOrder.HasQuadraticGroebnerBasis K (TauCeti.toricIdeal K (gluingCfg₁ A S₁ s₀)))
    (hB₁ : MonomialOrder.HasQuadraticGroebnerBasis K
      (TauCeti.toricIdeal K (gluingCfg₂ φ s₀ hs₀))) :
    MonomialOrder.HasQuadraticGroebnerBasis K
      (TauCeti.toricIdeal K (gluingFiberProdCfg φ s₀ hs₀)) := by
  have := Fintype.ofFinite V₁; have := Fintype.ofFinite V₂
  have hfp := MonomialOrder.hasQuadraticGroebnerBasis_toricIdeal_fiberProdConfig
      (a₁ := gluingCfg₁ A S₁ s₀) (a₂ := gluingCfg₂ φ s₀ hs₀)
      (c₁ := fun (f : RootedPartition V₁ s₀) (x : S₁) ↦ f.val x.val)
      (c₂ := fun (g : RootedPartition V₂ (φ ⟨s₀, hs₀⟩).val) (x : S₁) ↦ g.val (φ x).val)
      (π₁ := AddMonoidHom.snd _ _) (π₂ := AddMonoidHom.snd _ _)
      (fun _ ↦ rfl) (fun _ ↦ rfl) hA₁ hB₁
  exact hasQuadraticGroebnerBasis_toricIdeal_of_equiv
    (a₁ := TauCeti.fiberProdConfig (gluingCfg₁ A S₁ s₀) (gluingCfg₂ φ s₀ hs₀)
      (fun (f : RootedPartition V₁ s₀) (x : S₁) ↦ f.val x.val)
      (fun (g : RootedPartition V₂ (φ ⟨s₀, hs₀⟩).val) (x : S₁) ↦ g.val (φ x).val))
    (a₂ := gluingFiberProdCfg φ s₀ hs₀)
    (gluingFiberProdEquiv φ s₀ hs₀).symm (AddEquiv.refl _)
    (fun p ↦ by
      simp [gluingFiberProdCfg, Function.comp_apply, Equiv.apply_symm_apply]) hfp

/-- **Clique-Sum Theorem for Rooted Cut Ideals.**
If `A` and `B` are finite simple graphs whose rooted height-1 cut ideals admit quadratic Gröbner
bases, then the rooted height-1 cut ideal of their gluing `SimpleGraph.glue φ` along a clique of
cardinality `1` or `2` also admits a quadratic Gröbner basis. -/
theorem hasQuadraticGroebnerBasis_rootedHeightOneCutIdeal_glue_of_clique
    {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {A : SimpleGraph V₁} {B : SimpleGraph V₂} {S₁ : Set V₁} {S₂ : Set V₂}
    (φ : A.induce S₁ ≃g B.induce S₂) [Fintype A.edgeSet] [Fintype B.edgeSet]
    [Fintype (SimpleGraph.glue φ).edgeSet] (hclique : A.IsClique S₁)
    (hcard : S₁.ncard = 1 ∨ S₁.ncard = 2) (K : Type*) [Field K] (v₁ : V₁) (v₂ : V₂)
    (hA : MonomialOrder.HasQuadraticGroebnerBasis K (A.rootedHeightOneCutIdeal K v₁))
    (hB : MonomialOrder.HasQuadraticGroebnerBasis K (B.rootedHeightOneCutIdeal K v₂)) :
    ∃ v : GluingVertex φ,
      MonomialOrder.HasQuadraticGroebnerBasis K
        ((SimpleGraph.glue φ).rootedHeightOneCutIdeal K v) := by
  classical
  have := Fintype.ofFinite V₁; have := Fintype.ofFinite V₂
  have hS₁_nonempty : S₁.Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero ?_; rcases hcard with h1 | h2 <;> omega
  obtain ⟨s₀, hs₀⟩ := hS₁_nonempty
  let t₀ : V₂ := (φ ⟨s₀, hs₀⟩).val
  have ht₀ : t₀ ∈ S₂ := (φ ⟨s₀, hs₀⟩).property
  have hA₀ := (A.hasQuadraticGroebnerBasis_rootedHeightOneCutIdeal_iff v₁ s₀).mp hA
  have hB₀ := (B.hasQuadraticGroebnerBasis_rootedHeightOneCutIdeal_iff v₂ t₀).mp hB
  have hS₂_card : S₂.ncard = 1 ∨ S₂.ncard = 2 := by
    have hbij : Set.BijOn (fun x : S₁ ↦ (φ x).val) Set.univ S₂ :=
      ⟨fun x _ ↦ (φ x).property, fun x _ y _ hxy ↦ φ.injective (Subtype.ext hxy),
       fun y hy ↦ ⟨φ.symm ⟨y, hy⟩, Set.mem_univ _,
         congrArg Subtype.val (φ.apply_symm_apply ⟨y, hy⟩)⟩⟩
    have hnc : S₂.ncard = S₁.ncard := by rw [← hbij.ncard_eq, Set.ncard_univ, Nat.card_coe_set_eq]
    rwa [hnc]
  have hS₂_clique : B.IsClique S₂ := by
    intro x hx y hy hxy
    have hne' : φ.symm ⟨x, hx⟩ ≠ φ.symm ⟨y, hy⟩ :=
      fun h ↦ hxy (congrArg Subtype.val (φ.symm.injective.eq_iff.mp h))
    have hadj : (A.induce S₁).Adj (φ.symm ⟨x, hx⟩) (φ.symm ⟨y, hy⟩) :=
      hclique (φ.symm ⟨x, hx⟩).property (φ.symm ⟨y, hy⟩).property (fun h ↦ hne' (Subtype.ext h))
    simpa using φ.map_rel_iff.mpr hadj
  have htoric_a₁ : TauCeti.toricIdeal K (gluingCfg₁ A S₁ s₀) = A.rootedHeightOneCutIdeal K s₀ :=
    toricIdeal_rootedCutExponent_label s₀ S₁ hs₀ hclique hcard
      (fun (f : RootedPartition V₁ s₀) (x : S₁) ↦ f.val x.val)
      (fun x ↦ ⟨x.val, x.property, fun _ ↦ rfl⟩)
  have htoric_a₂ :
      TauCeti.toricIdeal K (gluingCfg₂ φ s₀ hs₀) = B.rootedHeightOneCutIdeal K t₀ :=
    toricIdeal_rootedCutExponent_label t₀ S₂ ht₀ hS₂_clique hS₂_card
      (fun (g : RootedPartition V₂ t₀) (x : S₁) ↦ g.val (φ x).val)
      (fun x ↦ ⟨(φ x).val, (φ x).property, fun _ ↦ rfl⟩)
  have hpull : TauCeti.toricIdeal K (gluingFiberProdCfg φ s₀ hs₀) =
      (SimpleGraph.glue φ).rootedHeightOneCutIdeal K (gluingInl φ s₀) :=
    le_antisymm (toricIdeal_gluing_le_rootedHeightOneCutIdeal φ K s₀ hs₀)
      (rootedHeightOneCutIdeal_glue_le_toricIdeal φ K s₀ hs₀ htoric_a₁)
  refine ⟨gluingInl φ s₀, hasQuadraticGroebnerBasis_congr hpull ?_⟩
  exact hasQuadraticGroebnerBasis_gluingFiberProdCfg φ K s₀ hs₀
    (hasQuadraticGroebnerBasis_congr htoric_a₁.symm hA₀)
    (hasQuadraticGroebnerBasis_congr htoric_a₂.symm hB₀)

/-- **Clique-Sum Theorem for Cut Ideals.**
If `A` and `B` are finite simple graphs whose rooted height-1 cut ideals admit quadratic Gröbner
bases and their gluing `SimpleGraph.glue φ` along a clique of cardinality `1` or `2` has at least
one edge, then the cut ideal of `SimpleGraph.glue φ` admits a quadratic Gröbner basis. -/
theorem hasQuadraticGroebnerBasis_cutIdeal_glue_of_clique
    {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {A : SimpleGraph V₁} {B : SimpleGraph V₂} {S₁ : Set V₁} {S₂ : Set V₂}
    (φ : A.induce S₁ ≃g B.induce S₂) [Fintype A.edgeSet] [Fintype B.edgeSet]
    [Finite (GluingVertex φ)] [Fintype (SimpleGraph.glue φ).edgeSet]
    (hedge : (SimpleGraph.glue φ).edgeSet.Nonempty)
    (hclique : A.IsClique S₁) (hcard : S₁.ncard = 1 ∨ S₁.ncard = 2)
    (K : Type*) [Field K] (v₁ : V₁) (v₂ : V₂)
    (hA : MonomialOrder.HasQuadraticGroebnerBasis K (A.rootedHeightOneCutIdeal K v₁))
    (hB : MonomialOrder.HasQuadraticGroebnerBasis K (B.rootedHeightOneCutIdeal K v₂)) :
    MonomialOrder.HasQuadraticGroebnerBasis K ((SimpleGraph.glue φ).cutIdeal K) := by
  classical
  have := Fintype.ofFinite (GluingVertex φ)
  obtain ⟨v, hv⟩ := hasQuadraticGroebnerBasis_rootedHeightOneCutIdeal_glue_of_clique
    φ hclique hcard K v₁ v₂ hA hB
  exact (SimpleGraph.glue φ).hasQuadraticGroebnerBasis_cutIdeal_of_rootedHeightOne hedge v hv

private theorem hasQuadraticGroebnerBasis_rootedHeightOneCutIdeal_singleVertex
    {W : Type*} [Fintype W] {H : SimpleGraph W} [Fintype H.edgeSet]
    (hcard : Fintype.card W = 1) (K : Type*) [Field K] (v₀ : W) :
    MonomialOrder.HasQuadraticGroebnerBasis K (H.rootedHeightOneCutIdeal K v₀) := by
  classical
  let _ : LinearOrder (RootedPartition W v₀) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let m : MonomialOrder (RootedPartition W v₀) := MonomialOrder.lex
  refine ⟨m, ∅, ?_, by simp⟩
  have hsub : Subsingleton (RootedPartition W v₀) := by
    refine ⟨fun S₁ S₂ ↦ Subtype.ext (funext fun x ↦ ?_)⟩
    have hxv : x = v₀ := ((Fintype.card_eq_one_iff.mp hcard).choose_spec x).trans
      ((Fintype.card_eq_one_iff.mp hcard).choose_spec v₀).symm
    rw [hxv, S₁.property, S₂.property]
  have hbot : H.rootedHeightOneCutIdeal K v₀ = ⊥ := by
    rw [rootedHeightOneCutIdeal_def, toricIdeal_eq_span, Ideal.span_eq_bot]
    rintro _ ⟨u, v, huv, rfl⟩
    let f₀ : RootedPartition W v₀ := ⟨fun _ ↦ false, rfl⟩
    have hueq : u = v := by
      ext S; have hS : S = f₀ := Subsingleton.elim _ _
      have hunit : ∀ w : RootedPartition W v₀ →₀ ℕ,
          (Finsupp.linearCombination ℕ
            (fun f ↦ (H.rootedCutExponent v₀ f, Finsupp.single () 1)) w).2 () = w f₀ := by
        intro w; induction w using Finsupp.induction_linear with
        | zero => simp
        | add a b iha ihb => simp [map_add, iha, ihb]
        | single f k => rw [Subsingleton.elim f f₀]; simp [Finsupp.linearCombination_single]
      rw [hS, ← hunit u, ← hunit v, huv]
    simp [hueq]
  rw [hbot, Finset.coe_empty]; exact (m.isReducedGroebnerBasis_empty (R := K)).isGroebnerBasis

private theorem hasQuadraticGroebnerBasis_rootedHeightOneCutIdeal_singleEdge
    {W : Type*} [Fintype W] {H : SimpleGraph W} [Fintype H.edgeSet]
    (hcard : Fintype.card W = 2) (htop : H = ⊤) (K : Type*) [Field K] :
    ∃ v₀ : W, MonomialOrder.HasQuadraticGroebnerBasis K (H.rootedHeightOneCutIdeal K v₀) := by
  classical
  let eW : W ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  let iso : H ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv := eW, map_rel_iff' := fun {a b} ↦ by simp [htop, eW.injective.eq_iff] }
  let v₀ : W := eW.symm 0
  refine ⟨v₀, ?_⟩
  have htop_bot : (⊤ : SimpleGraph (Fin 2)).rootedHeightOneCutIdeal K 0 = ⊥ := by
    rw [rootedHeightOneCutIdeal_def, toricIdeal_eq_span, Ideal.span_eq_bot]
    rintro _ ⟨u, v, huv, rfl⟩
    let f₀ : RootedPartition (Fin 2) 0 := ⟨fun _ ↦ false, rfl⟩
    let f₁ : RootedPartition (Fin 2) 0 := ⟨fun i ↦ decide (i = 1), rfl⟩
    let e₀ : (⊤ : SimpleGraph (Fin 2)).edgeSet := ⟨s(0, 1), by decide⟩
    have hne : f₀ ≠ f₁ := fun h ↦ by
      have h1 := congrFun (congrArg Subtype.val h) 1; simp [f₀, f₁] at h1
    have hcases : ∀ f : RootedPartition (Fin 2) 0, f = f₀ ∨ f = f₁ := by
      intro f; cases hf1 : f.val 1
      · left; apply Subtype.ext; ext i; fin_cases i <;> simp [f₀, f.property, hf1]
      · right; apply Subtype.ext; ext i; fin_cases i <;> simp [f₁, f.property, hf1]
    have h1_coord : ∀ w : RootedPartition (Fin 2) 0 →₀ ℕ,
        (Finsupp.linearCombination ℕ (fun f ↦
          ((⊤ : SimpleGraph (Fin 2)).rootedCutExponent 0 f, Finsupp.single () 1)) w).1 e₀ =
          w f₁ := by
      intro w; induction w using Finsupp.induction_linear with
      | zero => simp
      | add a b iha ihb => simp [map_add, iha, ihb]
      | single f k =>
        rw [Finsupp.linearCombination_single]
        rcases hcases f with hf | hf <;> rw [hf]
        · have h0 : (⊤ : SimpleGraph (Fin 2)).rootedCutExponent 0 f₀ e₀ = 0 := by
            rw [rootedCutExponent_def, cutExponent_apply]; simp [e₀, f₀]
          simp [h0, hne]
        · have h1 : (⊤ : SimpleGraph (Fin 2)).rootedCutExponent 0 f₁ e₀ = 1 := by
            rw [rootedCutExponent_def, cutExponent_apply]; simp [e₀, f₁]
          simp [h1]
    have htot_coord : ∀ w : RootedPartition (Fin 2) 0 →₀ ℕ,
        (Finsupp.linearCombination ℕ (fun f ↦
          ((⊤ : SimpleGraph (Fin 2)).rootedCutExponent 0 f, Finsupp.single () 1)) w).2 () =
          w f₀ + w f₁ := by
      intro w; induction w using Finsupp.induction_linear with
      | zero => simp
      | add a b iha ihb => simp [map_add, iha, ihb]; omega
      | single f k =>
        rcases hcases f with hf | hf <;> rw [hf] <;>
          simp [Finsupp.linearCombination_single, hne, hne.symm]
    have hf₁_eq : u f₁ = v f₁ := by rw [← h1_coord u, ← h1_coord v, huv]
    have hf₀_eq : u f₀ = v f₀ := by
      have htot := congrArg (fun x ↦ x.2 ()) huv
      rw [htot_coord u, htot_coord v, hf₁_eq] at htot; omega
    have hueq : u = v := by ext f; rcases hcases f with rfl | rfl <;> assumption
    simp [hueq]
  have htop_gb : MonomialOrder.HasQuadraticGroebnerBasis K
      ((⊤ : SimpleGraph (Fin 2)).rootedHeightOneCutIdeal K 0) := by
    let _ : LinearOrder (RootedPartition (Fin 2) 0) :=
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
    let m : MonomialOrder (RootedPartition (Fin 2) 0) := MonomialOrder.lex
    refine ⟨m, ∅, ?_, by simp⟩
    rw [htop_bot, Finset.coe_empty]; exact (m.isReducedGroebnerBasis_empty (R := K)).isGroebnerBasis
  have hiso := (H.hasQuadraticGroebnerBasis_rootedHeightOneCutIdeal_iso iso K v₀).mpr
  have hv₀_eq : iso v₀ = 0 := by simp [iso, v₀]
  rw [hv₀_eq] at hiso; exact hiso htop_gb

/-- **Connected Ring Graphs.**
Assuming the rooted height-1 cut ideal of every cycle `C_n` (`n ≥ 3`) admits a quadratic Gröbner
basis, the cut ideal of every connected ring graph `G` with at least one edge admits a quadratic
Gröbner basis. -/
theorem hasQuadraticGroebnerBasis_cutIdeal_of_isConnectedRingGraph
    {V : Type u} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.IsConnectedRingGraph) (hedge : G.edgeSet.Nonempty) (K : Type*) [Field K]
    (hCycle : ∀ (n : ℕ) (hn : 3 ≤ n),
      MonomialOrder.HasQuadraticGroebnerBasis K
        ((SimpleGraph.cycleGraph n).rootedHeightOneCutIdeal K ⟨0, by omega⟩)) :
    MonomialOrder.HasQuadraticGroebnerBasis K (G.cutIdeal K) := by
  classical
  have hrooted : ∀ {W : Type u} [Fintype W] {H : SimpleGraph W},
      H.IsConnectedRingGraph →
      ∃ v : W, MonomialOrder.HasQuadraticGroebnerBasis K (H.rootedHeightOneCutIdeal K v) := by
    intro W _ H hH
    induction hH with
    | @singleVertex W _ H hcard =>
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
      exact ⟨v₀, hasQuadraticGroebnerBasis_rootedHeightOneCutIdeal_singleVertex hcard K v₀⟩
    | @singleEdge W _ H hcard htop =>
      exact hasQuadraticGroebnerBasis_rootedHeightOneCutIdeal_singleEdge hcard htop K
    | @cycle W _ H n hn iso =>
      refine ⟨iso.symm ⟨0, by omega⟩, ?_⟩
      have hiso := (H.hasQuadraticGroebnerBasis_rootedHeightOneCutIdeal_iso iso K
        (iso.symm ⟨0, by omega⟩)).mpr
      rw [iso.apply_symm_apply] at hiso; exact hiso (hCycle n hn)
    | @iso W W' _ _ H H' _ iso' ih =>
      obtain ⟨v, hv⟩ := ih
      exact ⟨iso' v, (H.hasQuadraticGroebnerBasis_rootedHeightOneCutIdeal_iso iso' K v).mp hv⟩
    | @glue W₁ W₂ _ _ H₁ H₂ S₁ S₂ φ _ _ _ hclique hcard ih₁ ih₂ =>
      obtain ⟨v₁, hv₁⟩ := ih₁; obtain ⟨v₂, hv₂⟩ := ih₂
      exact hasQuadraticGroebnerBasis_rootedHeightOneCutIdeal_glue_of_clique
        φ hclique hcard K v₁ v₂ hv₁ hv₂
  obtain ⟨v, hv⟩ := hrooted hG
  exact G.hasQuadraticGroebnerBasis_cutIdeal_of_rootedHeightOne hedge v hv

/-- **Ring Graphs.**
Assuming the rooted height-1 cut ideal of every cycle `C_n` (`n ≥ 3`) admits a quadratic Gröbner
basis, the cut ideal of every connected ring graph `G` with at least one edge admits a quadratic
Gröbner basis. -/
theorem hasQuadraticGroebnerBasis_cutIdeal_of_isRingGraph
    {V : Type u} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.IsRingGraph) (hconn : G.Connected) (hedge : G.edgeSet.Nonempty)
    (K : Type*) [Field K]
    (hCycle : ∀ (n : ℕ) (hn : 3 ≤ n),
      MonomialOrder.HasQuadraticGroebnerBasis K
        ((SimpleGraph.cycleGraph n).rootedHeightOneCutIdeal K ⟨0, by omega⟩)) :
    MonomialOrder.HasQuadraticGroebnerBasis K (G.cutIdeal K) :=
  hasQuadraticGroebnerBasis_cutIdeal_of_isConnectedRingGraph
    (isConnectedRingGraph_iff_isRingGraph_and_connected.mpr ⟨hG, hconn⟩) hedge K hCycle

/-- **Trees.**
The cut ideal of every finite tree with at least one edge admits a quadratic Gröbner basis. -/
theorem hasQuadraticGroebnerBasis_cutIdeal_of_isTree
    {V : Type u} [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.IsTree) (hedge : G.edgeSet.Nonempty) (K : Type*) [Field K] :
    MonomialOrder.HasQuadraticGroebnerBasis K (G.cutIdeal K) := by
  classical
  have := Fintype.ofFinite V
  have hmain : ∀ (n : ℕ) {W : Type u} [Fintype W] {H : SimpleGraph W} [Fintype H.edgeSet],
      H.IsTree → Fintype.card W = n →
      ∃ v : W, MonomialOrder.HasQuadraticGroebnerBasis K (H.rootedHeightOneCutIdeal K v) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ H _ hH hn
      have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr hH.connected.nonempty
      rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | hn3
      · obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
        exact ⟨v₀, hasQuadraticGroebnerBasis_rootedHeightOneCutIdeal_singleVertex hn K v₀⟩
      · have htop : H = ⊤ := by
          ext x y; simp only [top_adj, ne_eq]; refine ⟨Adj.ne, fun hne ↦ ?_⟩
          obtain ⟨p⟩ := hH.connected x y
          cases p with
          | nil => exact absurd rfl hne
          | @cons _ z _ hadj _ =>
            have hzy : z = y := by
              by_contra hzy
              have hsub : ({x, y, z} : Finset W).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [hne, hadj.ne]),
                  Finset.card_pair (Ne.symm hzy)]
              have := Finset.card_le_univ ({x, y, z} : Finset W); omega
            rwa [← hzy]
        exact hasQuadraticGroebnerBasis_rootedHeightOneCutIdeal_singleEdge hn htop K
      · have _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨v, hv⟩ := hH.exists_vert_degree_one_of_nontrivial
        obtain ⟨u, huv, hu_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
        let W' := {x : W // x ≠ v}
        let H' : SimpleGraph W' := H.induce ({v}ᶜ : Set W)
        have hH'_tree : H'.IsTree :=
          ⟨hH.connected.induce_compl_singleton_of_degree_eq_one hv, hH.isAcyclic.induce _⟩
        have hcard' : Fintype.card W' < n := by
          rw [← hn]; exact Fintype.card_subtype_lt (p := fun x : W ↦ x ≠ v) (x := v) (by simp)
        obtain ⟨v₁, hv₁⟩ := ih (Fintype.card W') hcard' hH'_tree rfl
        let K₂ : SimpleGraph (ULift.{u} (Fin 2)) := ⊤
        obtain ⟨v₂, hv₂⟩ :=
          hasQuadraticGroebnerBasis_rootedHeightOneCutIdeal_singleEdge (H := K₂) (by simp) rfl K
        let u' : W' := ⟨u, huv.ne.symm⟩
        let S₁ : Set W' := {u'}; let S₂ : Set (ULift.{u} (Fin 2)) := {⟨0⟩}
        let φ : H'.induce S₁ ≃g K₂.induce S₂ :=
          { toFun := fun _ ↦ ⟨⟨0⟩, rfl⟩, invFun := fun _ ↦ ⟨u', rfl⟩
            left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hx).symm
            right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hy).symm
            map_rel_iff' := fun {a b} ↦ by
              have ha : a = ⟨u', rfl⟩ := Subtype.ext (Set.mem_singleton_iff.mp a.property)
              have hb : b = ⟨u', rfl⟩ := Subtype.ext (Set.mem_singleton_iff.mp b.property)
              subst ha; subst hb; simp }
        let iso : SimpleGraph.glue φ ≃g H :=
          { toFun := Quotient.lift
              (fun x ↦ match x with | .inl a => a.val | .inr ⟨0⟩ => u | .inr ⟨1⟩ => v)
              (by
                rintro (a₁ | ⟨i₁⟩) (a₂ | ⟨i₂⟩) h
                · simp only [gluingSetoid_inl_inl] at h; rw [h]
                · obtain ⟨ha, hi, _⟩ := h
                  rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hi]
                · obtain ⟨ha, hi, _⟩ := h
                  rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hi]
                · simp only [gluingSetoid_inr_inr] at h; rw [h])
            invFun := fun y ↦ if hy : y = v then gluingInr φ ⟨1⟩ else gluingInl φ ⟨y, hy⟩
            left_inv := fun z ↦ Quotient.inductionOn z fun x ↦ by
              rcases x with a | ⟨⟨_ | _ | m, hm⟩⟩
              · rw [Quotient.lift_mk]; dsimp only
                rw [dite_eq_right (fun h ↦ absurd h a.property)]; rfl
              · rw [Quotient.lift_mk]; dsimp only; rw [dite_eq_right (fun h ↦ absurd h huv.ne.symm)]
                exact (gluingInr_apply_eq_gluingInl φ ⟨⟨0⟩, rfl⟩).symm
              · rw [Quotient.lift_mk]; dsimp only; simp only [↓reduceDIte]; rfl
              · omega
            right_inv := fun y ↦ by
              by_cases hy : y = v
              · subst hy; dsimp only; simp only [↓reduceDIte]; rfl
              · dsimp only; rw [dite_eq_right (fun h ↦ absurd h hy)]; rfl
            map_rel_iff' := fun {z₁ z₂} ↦ by
              have h0 : gluingInr φ ⟨0⟩ = gluingInl φ u' :=
                gluingInr_apply_eq_gluingInl φ ⟨⟨0⟩, rfl⟩
              have h_leaf (a : W') : H.Adj a.val v ↔
                  (SimpleGraph.glue φ).Adj (gluingInl φ a) (gluingInr φ ⟨1⟩) := by
                refine ⟨fun hadj ↦ ?_, ?_⟩
                · have ha_eq : a = u' := Subtype.ext (hu_uniq a.val hadj.symm)
                  rw [ha_eq, ← h0]; exact (glue_adj_inr_inr φ _ _).mpr (by decide)
                · rintro (⟨c₁, c₂, _, h₂, _⟩ | ⟨⟨j₁⟩, ⟨j₂⟩, h₁, _, _⟩)
                  · obtain ⟨_, hj, _⟩ := (gluingInl_eq_gluingInr_iff φ).mp h₂
                    cases (Set.mem_singleton_iff.mp hj : (⟨1⟩ : ULift.{u} (Fin 2)) = ⟨0⟩)
                  · obtain ⟨ha, _, _⟩ := (gluingInr_eq_gluingInl_iff φ).mp h₁
                    rw [Set.mem_singleton_iff.mp ha]; exact huv.symm
              refine Quotient.inductionOn₂ z₁ z₂ fun x₁ x₂ ↦ ?_
              rcases x₁ with a₁ | ⟨i₁⟩ <;> rcases x₂ with a₂ | ⟨i₂⟩
              · exact (glue_adj_inl_inl φ a₁ a₂).symm
              · fin_cases i₂
                · change H.Adj a₁.val u ↔
                    (SimpleGraph.glue φ).Adj (gluingInl φ a₁) (gluingInr φ ⟨0⟩)
                  rw [h0, glue_adj_inl_inl]; rfl
                · exact h_leaf a₁
              · fin_cases i₁
                · change H.Adj u a₂.val ↔
                    (SimpleGraph.glue φ).Adj (gluingInr φ ⟨0⟩) (gluingInl φ a₂)
                  rw [h0, glue_adj_inl_inl]; rfl
                · exact ⟨fun h ↦ ((h_leaf a₂).mp h.symm).symm,
                    fun h ↦ ((h_leaf a₂).mpr h.symm).symm⟩
              · fin_cases i₁ <;> fin_cases i₂
                · simp [K₂]
                · exact ⟨fun _ ↦ (glue_adj_inr_inr φ _ _).mpr (by decide), fun _ ↦ huv.symm⟩
                · exact ⟨fun _ ↦ (glue_adj_inr_inr φ _ _).mpr (by decide), fun _ ↦ huv⟩
                · simp [K₂] }
        obtain ⟨vg, hvg⟩ := hasQuadraticGroebnerBasis_rootedHeightOneCutIdeal_glue_of_clique
          φ (isClique_singleton u') (Or.inl (Set.ncard_singleton u')) K v₁ v₂ hv₁ hv₂
        exact ⟨iso vg, ((SimpleGraph.glue φ).hasQuadraticGroebnerBasis_rootedHeightOneCutIdeal_iso
          iso K vg).mp hvg⟩
  obtain ⟨v, hv⟩ := hmain (Fintype.card V) hG rfl
  exact G.hasQuadraticGroebnerBasis_cutIdeal_of_rootedHeightOne hedge v hv

end CliqueSum

end SimpleGraph
