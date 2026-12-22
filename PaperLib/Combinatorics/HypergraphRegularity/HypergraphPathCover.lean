module

public import PaperLib.Combinatorics.Hypergraph.Uniform

import PaperLib.Combinatorics.HypergraphRegularity.CompletePartitePacking
import PaperLib.Combinatorics.HypergraphRegularity.TightWalkConnect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete `k`-Partite Tiling Cover

Proves `exists_complete_kpartite_tiling`.
-/

public section

open Finset Finpartition

namespace TauCeti.UniformHypergraph

private lemma finBij {α : Type*} [DecidableEq α] {m : ℕ} {S : Finset α} (h : #S = m) :
    ∃ f : Fin m → α, Function.Injective f ∧ univ.image f = S := by
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simpa using h)).symm
  exact ⟨fun i ↦ (e i).val, Subtype.val_injective.comp e.injective, by
    ext u; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun h ↦ ⟨e.symm ⟨u, h⟩, by simp⟩⟩⟩

private noncomputable def redG {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (P : Finpartition (univ : Finset V)) (ε d : ℝ) :
    UniformHypergraph k P.parts := by
  classical
  exact ⟨((univ : Finset P.parts).powersetCard k).filter fun e ↦
      ∃ C : Fin k → P.parts, univ.image C = e ∧
        H.IsBoxRegular ε (fun i ↦ (C i : Finset V)) ∧
        d ≤ H.boxDensity (fun i ↦ (C i : Finset V)),
    fun _ h ↦ (mem_powersetCard.mp (mem_filter.mp h).1).2⟩

private lemma badCodeg_le.{u} {k : ℕ} (hk : 3 ≤ k)
    {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V)
    (P : Finpartition (univ : Finset V)) {γ' ε : ℝ} (hγp : 0 < γ') (hγh : γ' ≤ 1 / 2)
    (hd : ∀ σ : Finset V, #σ = k - 1 → (1 / 2 + γ') * Fintype.card V ≤ H.codegree σ)
    (hPir : (#(H.irregularBoxes ε P) : ℝ) ≤ ε * (#P.parts : ℝ) ^ k)
    (hkt : 16 * (k : ℝ) / γ' ≤ #P.parts) (h16t : 16 * (#P.parts : ℝ) / γ' ≤ Fintype.card V)
    (hhi : ∀ U : P.parts, (#(U : Finset V) : ℝ) ≤ (Fintype.card V : ℝ) / #P.parts + 1) :
    (#(((univ : Finset P.parts).powersetCard (k - 1)).filter fun S ↦
      ((redG H P ε (γ' / 4)).codegree S : ℝ) < (1 / 2 + γ' / 4) * #P.parts) : ℝ) ≤
      (4 * ε / γ') * (#P.parts : ℝ) ^ (k - 1) := by
  classical
  let R := redG H P ε (γ' / 4)
  let nr : ℝ := Fintype.card V; let tr : ℝ := #P.parts
  have htr : 0 < tr := lt_of_lt_of_le (by positivity) hkt
  have hnr : 0 < nr := lt_of_lt_of_le (by positivity) h16t
  let Bad := ((univ : Finset P.parts).powersetCard (k - 1)).filter fun S ↦
    (R.codegree S : ℝ) < (1 / 2 + γ' / 4) * tr
  choose ord hoi hom using fun (S : Finset P.parts) (hS : #S = k - 1) ↦ finBij hS
  let eF : Fin ((k - 1) + 1) ≃ Fin k := finCongr (by omega)
  let mkB (σ : Fin (k - 1) → P.parts) (W : P.parts) (i : Fin k) :=
    Fin.snoc (α := fun _ ↦ P.parts) σ W (eF.symm i)
  have himg : ∀ {α : Type u} [DecidableEq α] (x : Fin (k - 1) → α) (v : α),
      univ.image (fun i ↦ Fin.snoc (α := fun _ ↦ α) x v (eF.symm i)) =
        insert v (univ.image x) := fun x v ↦ by
    ext u; simp only [mem_image, mem_univ, true_and, mem_insert]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨eF (Fin.last _), by simp [h]⟩)
      fun ⟨j, hj⟩ ↦ ⟨eF j.castSucc, by simp [hj]⟩⟩
    obtain ⟨q, rfl⟩ := eF.surjective i; rw [Equiv.symm_apply_apply] at hi
    cases q using Fin.lastCases with
    | last => left; simpa using hi.symm
    | cast j => right; exact ⟨j, by simpa using hi⟩
  let irE (S : Finset P.parts) :=
    if hS : #S = k - 1 then (univ \ S).filter fun W ↦ mkB (ord S hS) W ∈ H.irregularBoxes ε P
    else ∅
  have ha : ∀ S ∈ Bad, (γ' / 4) * tr < #(irE S) := fun S hS ↦ by
    obtain ⟨h1, h2⟩ := mem_filter.mp hS
    have hSc : #S = k - 1 := (mem_powersetCard.mp h1).2
    let σ := ord S hSc
    let mV (W : P.parts) (i : Fin k) : Finset V := mkB σ W i
    let Pσ := Fintype.piFinset fun j ↦ (σ j : Finset V)
    let E (x : Fin (k - 1) → V) :=
      (univ \ S).biUnion fun W ↦ (W : Finset V).filter fun v ↦ insert v (univ.image x) ∈ H.edges
    have hP0 : (0 : ℝ) < #Pσ := by
      rw [Fintype.card_piFinset, Nat.cast_prod]
      exact prod_pos fun j _ ↦ Nat.cast_pos.mpr (card_pos.mpr (P.nonempty_of_mem_parts
          (σ j).property))
    have hb : ∀ x ∈ Pσ, (1 / 2 + γ') * nr - ((k - 1 : ℕ) : ℝ) * (nr / tr + 1) ≤ #(E x) :=
      fun x hx ↦ by
        have hi : Function.Injective x := fun a b h ↦ by_contra fun hn ↦ disjoint_left.mp
          (P.disjoint (σ a).property (σ b).property (Subtype.coe_ne_coe.2 ((hoi S hSc).ne hn)))
          (Fintype.mem_piFinset.1 hx a) (h ▸ Fintype.mem_piFinset.1 hx b)
        have hc : #(univ.image x) = k - 1 := by rw [card_image_of_injective _ hi]; simp
        let Nx := H.codegNeighbors (univ.image x)
        have h3 : (1 / 2 + γ') * nr ≤ #Nx := by
          rw [H.card_codegNeighbors_eq_codegree (by omega) hc]; exact hd _ hc
        let Uσ := S.biUnion fun U : P.parts ↦ (U : Finset V)
        have h4 : (#Uσ : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (nr / tr + 1) :=
          ((Nat.cast_le.mpr card_biUnion_le).trans_eq (Nat.cast_sum _ _)).trans <|
            (sum_le_sum fun U _ ↦ hhi U).trans_eq (by rw [sum_const, nsmul_eq_mul, hSc])
        have h5 : Nx \ Uσ ⊆ E x := fun v hv ↦ by
          obtain ⟨h5, h6⟩ := mem_sdiff.mp hv; have hp := P.mem_part (mem_univ v)
          let W : P.parts := ⟨P.part v, P.part_mem.2 (mem_univ v)⟩
          exact mem_biUnion.mpr ⟨W, mem_sdiff.mpr ⟨mem_univ _, fun hW ↦
            h6 (mem_biUnion.mpr ⟨W, hW, hp⟩)⟩,
            mem_filter.mpr ⟨hp, (mem_codegNeighbors_iff.mp h5).2⟩⟩
        have : (#Nx : ℝ) ≤ #(Nx \ Uσ) + #Uσ := by
          exact_mod_cast (card_le_card fun v hv ↦ by by_cases h : v ∈ Uσ <;> simp [hv, h]).trans
            (card_union_le _ _)
        linarith [Nat.cast_le (α := ℝ).mpr (card_le_card h5)]
    have hc : ∑ x ∈ Pσ, #(E x) = ∑ W ∈ univ \ S, #(H.boxEdges (mV W)) := by
      dsimp only [E]
      rw [sum_congr rfl fun x _ ↦ card_biUnion fun (a : P.parts) _ (b : P.parts) _ hn ↦
        Disjoint.mono (filter_subset _ _) (filter_subset _ _)
          (show Disjoint (a : Finset V) (b : Finset V) from
            P.disjoint a.property b.property (Subtype.coe_ne_coe.2 hn)), sum_comm]
      refine sum_congr rfl fun W _ ↦ ?_
      rw [← card_sigma]
      refine card_bij (fun p _ i ↦ Fin.snoc (α := fun _ ↦ V) p.1 p.2 (eF.symm i)) (fun p hp ↦ ?_)
        (fun _ _ _ _ h ↦ Sigma.ext (funext fun j ↦ by simpa using congrFun h (eF j.castSucc))
          (by simpa using congrFun h (eF (Fin.last _))))
        (fun y hy ↦ ?_)
      · obtain ⟨hx, hv⟩ := mem_sigma.mp hp; obtain ⟨hW, he⟩ := mem_filter.mp hv
        rw [H.mem_boxEdges, himg]
        exact ⟨fun i ↦ by
          obtain ⟨q, rfl⟩ := eF.surjective i
          cases q using Fin.lastCases with
          | last => simpa [mV, mkB] using hW
          | cast j => simpa [mV, mkB] using Fintype.mem_piFinset.1 hx j, he⟩
      · obtain ⟨h3, h4⟩ := H.mem_boxEdges.mp hy
        let x (j : Fin (k - 1)) := y (eF j.castSucc); let v := y (eF (Fin.last _))
        have hs : (fun i ↦ Fin.snoc (α := fun _ ↦ V) x v (eF.symm i)) = y := funext fun i ↦ by
          obtain ⟨q, rfl⟩ := eF.surjective i
          cases q using Fin.lastCases <;> simp [x, v]
        refine ⟨⟨x, v⟩, mem_sigma.mpr ⟨Fintype.mem_piFinset.2 fun j ↦ by
            simpa [mV, mkB] using h3 (eF j.castSucc),
          mem_filter.mpr ⟨by simpa [mV, mkB] using h3 (eF (Fin.last _)), by
            rwa [← himg, hs]⟩⟩, hs⟩
    have he : (1 / 2 + γ') * nr - ((k - 1 : ℕ) : ℝ) * (nr / tr + 1) ≤
        ∑ W ∈ univ \ S, (H.boxDensity (mV W) : ℝ) * #(W : Finset V) := by
      refine le_of_mul_le_mul_left ?_ hP0
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum hb).trans_eq ?_
      rw [← Nat.cast_sum, hc, Nat.cast_sum, mul_sum]
      refine sum_congr rfl fun W _ ↦ ?_
      have hp : (∏ i, (#(mV W i) : ℝ)) = (#Pσ : ℝ) * #(W : Finset V) := by
        rw [← eF.prod_comp, Fin.prod_univ_castSucc, Fintype.card_piFinset, Nat.cast_prod]
        simp [mV, mkB]
      have h3 : (0 : ℝ) < #(W : Finset V) :=
        Nat.cast_pos.mpr (card_pos.mpr (P.nonempty_of_mem_parts W.property))
      rw [boxDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Nat.cast_prod, hp]
      field_simp [hP0.ne', h3.ne']
    have hf : ∑ W ∈ univ \ S, (H.boxDensity (mV W) : ℝ) * #(W : Finset V) ≤
        ((R.codegree S : ℝ) + (γ' / 4) * tr + #(irE S)) * (nr / tr + 1) := by
      let B₁ := (univ \ S).filter (· ∈ R.codegNeighbors S)
      have h3 : (#B₁ : ℝ) ≤ R.codegree S := Nat.cast_le.mpr <| by
        rw [← R.card_codegNeighbors_eq_codegree (by omega) hSc]
        exact card_le_card fun _ h ↦ (mem_filter.mp h).2
      have h4 : ∀ W ∈ univ \ S, (H.boxDensity (mV W) : ℝ) * #(W : Finset V) ≤
          ((if W ∈ B₁ then (1 : ℝ) else 0) + γ' / 4 + (if W ∈ irE S then (1 : ℝ) else 0)) *
            (nr / tr + 1) := fun W hW ↦ by
        have h5 : (H.boxDensity (mV W) : ℝ) ≤ 1 := by exact_mod_cast H.boxDensity_le_one _
        refine mul_le_mul ?_ (hhi W) (Nat.cast_nonneg _) (by positivity)
        split_ifs with ha hb hb <;> try linarith
        exact not_lt.mp fun h6 ↦ ha (mem_filter.mpr ⟨hW, mem_codegNeighbors_iff.mpr
          ⟨(mem_sdiff.mp hW).2, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
            rw [card_insert_of_notMem (mem_sdiff.mp hW).2, hSc]; omega⟩,
            mkB σ W, by rw [himg, hom S hSc], not_not.mp fun h ↦ hb <| by
              simp only [irE, hSc, ↓reduceDIte]
              exact mem_filter.mpr ⟨hW, mem_irregularBoxes_iff.mpr h⟩,
            by linarith⟩⟩⟩)
      refine ((sum_le_sum h4).trans_eq (sum_mul _ _ _).symm).trans <|
        mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h5 : irE S ⊆ univ \ S := by simp only [irE, hSc, ↓reduceDIte]; exact filter_subset _ _
      rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, sum_boole, sum_boole,
        filter_mem_eq_inter, filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _),
        inter_eq_right.mpr h5]
      have h6 : (#(univ \ S) : ℝ) ≤ tr := by
        simpa [tr] using Nat.cast_le (α := ℝ).mpr (card_le_univ (univ \ S))
      change (#B₁ : ℝ) + #(univ \ S) * (γ' / 4) + #(irE S) ≤ _
      linarith [mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ γ' / 4)]
    by_contra h; push Not at h
    let c := 1 / 2 + (13 / 16 : ℝ) * γ'
    have h3 : ((k - 1 : ℕ) : ℝ) ≤ (γ' / 16) * tr := by
      linarith [(div_le_iff₀ hγp).mp hkt, Nat.cast_le (α := ℝ).mpr (Nat.sub_le k 1)]
    have h4 : nr / tr + 1 ≤ (1 + γ' / 16) * (nr / tr) := by
      have : (1 : ℝ) ≤ (γ' / 16) * (nr / tr) := by
        rw [mul_div_assoc', le_div_iff₀ htr]; linarith [(div_le_iff₀ hγp).mp h16t]
      linarith
    have h5 : (R.codegree S : ℝ) + (γ' / 4) * tr + #(irE S) + ((k - 1 : ℕ) : ℝ) < c * tr := by
      dsimp [c]; linarith
    have h6 : c * tr * ((1 + γ' / 16) * (nr / tr)) = c * (1 + γ' / 16) * nr := by
      field_simp [htr.ne']
    have h7 : c * (1 + γ' / 16) ≤ 1 / 2 + γ' := by dsimp [c]; nlinarith only [hγp, hγh]
    nlinarith only [he, hf, mul_lt_mul_of_pos_right h5 (by positivity : 0 < nr / tr + 1),
      mul_le_mul_of_nonneg_left h4 (by dsimp [c]; positivity : 0 ≤ c * tr), h6, h7, hnr]
  have hb : ∑ S ∈ Bad, #(irE S) ≤ #(H.irregularBoxes ε P) := by
    rw [← card_sigma]
    have h1 {p : Σ _ : Finset P.parts, P.parts} (hp : p ∈ Bad.sigma irE) : #p.1 = k - 1 :=
      (mem_powersetCard.mp (mem_filter.mp (mem_sigma.mp hp).1).1).2
    let φ (p : Σ _ : Finset P.parts, P.parts) : Fin k → P.parts :=
      if h : #p.1 = k - 1 then mkB (ord p.1 h) p.2 else fun _ ↦ p.2
    refine card_le_card_of_injOn φ (fun p hp ↦ ?_) (fun p₁ ha p₂ hb h ↦ ?_)
    · have hc := h1 hp; have h2 := (mem_sigma.mp hp).2
      simp only [irE, hc, ↓reduceDIte] at h2; simpa [φ, hc] using (mem_filter.mp h2).2
    · have h2 := h1 ha; have h3 := h1 hb
      simp only [φ, h2, h3, ↓reduceDIte] at h
      refine Sigma.ext (by
          rw [← hom p₁.1 h2, ← hom p₂.1 h3]; congr 1
          exact funext fun j ↦ by simpa [mkB] using congrFun h (eF j.castSucc))
        (by simpa [mkB] using congrFun h (eF (Fin.last _)))
  have hc : (#Bad : ℝ) * ((γ' / 4) * tr) ≤ ε * tr ^ k :=
    (by rw [← nsmul_eq_mul, ← sum_const] : _ = ∑ _ ∈ Bad, ((γ' / 4) * tr)).trans_le <|
      (sum_le_sum fun S hS ↦ (ha S hS).le).trans <|
        ((Nat.cast_sum _ _).symm.trans_le (Nat.cast_le.mpr hb)).trans hPir
  refine le_of_mul_le_mul_left ?_ (mul_pos (by positivity : 0 < γ' / 4) htr)
  have : ((γ' / 4) * tr) * ((4 * ε / γ') * tr ^ (k - 1)) = ε * tr ^ k := by
    rw [show tr ^ k = tr * tr ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
    field_simp [hγp.ne']
  linarith

/-- Regularity `K_k(M)` tiling cover for Dirac-codegree `k`-uniform hypergraphs (`k ≥ 3`). -/
theorem exists_complete_kpartite_tiling.{u} {k M : ℕ} (hk : 3 ≤ k) (hM : 1 ≤ M)
    {γ ε_cov : ℝ} (hγ : 0 < γ) (hε_cov : 0 < ε_cov) :
    ∃ N₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V),
        N₀ ≤ Fintype.card V →
        (∀ σ : Finset V, #σ = k - 1 →
          (1 / 2 + γ) * (Fintype.card V : ℝ) ≤ (H.codegree σ : ℝ)) →
        ∃ (s : ℕ) (f : Fin s → Fin k → Fin M → V),
          (Function.Injective (fun p : Fin s × Fin k × Fin M ↦ f p.1 p.2.1 p.2.2)) ∧
          (∀ (r : Fin s) (σ : Fin k → Fin M),
            univ.image (fun i : Fin k ↦ f r i (σ i)) ∈ H.edges) ∧
          ((Fintype.card V - s * (k * M) : ℕ) : ℝ) ≤ ε_cov * (Fintype.card V : ℝ) := by
  let γ' := min γ (1 / 2)
  have hγp : 0 < γ' := lt_min hγ (by norm_num)
  have hγh : γ' ≤ 1 / 2 := min_le_right _ _
  let εU := min (ε_cov / 2) (1 / 2)
  have h1 : 0 < εU := lt_min (by positivity) (by norm_num)
  let cb := (εU / 4) ^ (k - 1) / (((k - 1).factorial : ℕ) : ℝ)
  have : 0 < cb := by positivity
  let ε := min (min (ε_cov / 4) (γ' / 8)) ((γ' / 8) * cb)
  have hεp : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have h2 : ε ≤ γ' / 8 := (min_le_left _ _).trans (min_le_right _ _)
  let t₀ := max (Nat.ceil (16 * (k : ℝ) / γ') + 1) (Nat.ceil (4 * (k : ℝ) / εU) + 1)
  obtain ⟨T, -, hReg⟩ := exists_equitable_weak_regular_partition.{u}
    (r := k) (by omega) hεp t₀ (le_trans (by omega) (le_max_left _ _))
  obtain ⟨Ne, -, hErd⟩ := exists_complete_rpartite_of_dense.{u}
    (r := k) (M := M) (by omega) hM (by positivity : 0 < (γ' / 4) / 2)
  let N₀ := max (max T (Nat.ceil (16 * (T : ℝ) / γ') + 1))
    (max (Nat.ceil (8 * (T : ℝ) / ε_cov) + 1) (Nat.ceil (2 * (T : ℝ) * Ne / ε) + 1))
  refine ⟨N₀, fun {V} _ _ H hV hd0 ↦ ?_⟩
  classical
  have hd : ∀ σ : Finset V, #σ = k - 1 →
      (1 / 2 + γ') * (Fintype.card V : ℝ) ≤ H.codegree σ := fun σ hσ ↦
    (mul_le_mul_of_nonneg_right (by linarith [min_le_left γ (1 / 2)]) (Nat.cast_nonneg _)).trans
      (hd0 σ hσ)
  let n := Fintype.card V; let nr : ℝ := n
  have hTn : T ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hV
  obtain ⟨P, hP, h3, h4, hPir⟩ := hReg H hTn
  let t := #P.parts; let tr : ℝ := t
  have htp : 0 < t := by omega
  have htr : 0 < tr := Nat.cast_pos.mpr htp
  have hnr : 0 < nr := Nat.cast_pos.mpr (by omega)
  have htT : tr ≤ T := Nat.cast_le.mpr h4
  have hce : ∀ {x : ℝ} {m : ℕ}, Nat.ceil x ≤ m → x ≤ m :=
    fun h ↦ (Nat.le_ceil _).trans (Nat.cast_le.mpr h)
  let R := redG H P ε (γ' / 4)
  have hhiN (U : P.parts) : #(U : Finset V) ≤ n / t + 1 := by
    simpa [n, t, card_univ] using hP.card_part_le_average_add_one U.property
  have hloN (U : P.parts) : n / t ≤ #(U : Finset V) := by
    simpa [n, t, card_univ] using hP.average_le_card_part U.property
  have hhi : ∀ U : P.parts, (#(U : Finset V) : ℝ) ≤ nr / tr + 1 := fun U ↦ by
    have ha : (#(U : Finset V) : ℝ) ≤ (n / t : ℕ) + 1 := by exact_mod_cast hhiN U
    have hb : ((n / t : ℕ) : ℝ) ≤ nr / tr := (le_div_iff₀ htr).mpr <| by
      dsimp [nr, tr]; exact_mod_cast Nat.div_mul_le_self n t
    linarith
  have hlo : ∀ U : P.parts, nr / (2 * tr) ≤ #(U : Finset V) := fun U ↦
    (div_le_iff₀ (by positivity)).mpr <| by
      have ha : n ≤ 2 * t * #(U : Finset V) := by
        have := hloN U; have := Nat.div_add_mod n t; have := Nat.mod_lt n htp
        have := Nat.div_pos (h4.trans hTn) htp; nlinarith
      rw [mul_comm]; dsimp [nr, tr]; exact_mod_cast ha
  have h5 := badCodeg_le hk H P hγp hγh hd hPir (hce (by omega))
    ((div_le_div_of_nonneg_right (by linarith : 16 * tr ≤ 16 * T) hγp.le).trans (hce (by omega)))
    hhi
  have h6 : (#(((univ : Finset P.parts).powersetCard (k - 1)).filter fun σ ↦
      (R.codegree σ : ℝ) < (1 / 2 + γ' / 4) * Fintype.card P.parts) : ℝ) <
      (((Nat.ceil (εU * Fintype.card P.parts) - (k - 1)).choose (k - 1) : ℕ) : ℝ) := by
    rw [show (Fintype.card P.parts : ℝ) = tr by simp [t, tr]]
    let b := Nat.ceil (εU * tr) - (k - 1)
    have ha := (div_le_iff₀ h1).mp (hce (by omega) : 4 * (k : ℝ) / εU ≤ tr)
    have hb : ((k - 1 : ℕ) : ℝ) ≤ k := Nat.cast_le.mpr (Nat.sub_le _ _)
    have hc := Nat.le_ceil (εU * tr)
    have he : (εU / 2) * tr ≤ b := by
      rw [Nat.cast_sub (Nat.cast_le (α := ℝ).mp (by linarith) : k - 1 ≤ _)]; linarith
    have hf : cb * tr ^ (k - 1) ≤ (b.choose (k - 1) : ℝ) := by
      refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr (Nat.factorial_pos (k - 1)))
      have hg : (((k - 1).factorial : ℕ) : ℝ) * (cb * tr ^ (k - 1)) =
          ((εU / 4) * tr) ^ (k - 1) := by
        dsimp [cb]; rw [mul_pow]; field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos _)).ne']
      rw [hg, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_prod_range, Nat.cast_prod,
        show ((εU / 4) * tr) ^ (k - 1) = ∏ _ ∈ range (k - 1), ((εU / 4) * tr) by
          rw [prod_const, card_range]]
      refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
      have : (j : ℝ) ≤ k := Nat.cast_le.mpr (by have := mem_range.mp hj; omega)
      rw [Nat.cast_sub (Nat.cast_le (α := ℝ).mp (by linarith) : j ≤ b)]; linarith
    have : ε ≤ (γ' / 8) * cb := min_le_right _ _
    have hg : 4 * ε / γ' ≤ cb / 2 := (div_le_iff₀ hγp).mpr (by linarith)
    have hh : 0 < cb * tr ^ (k - 1) := by positivity
    nlinarith only [h5, hf, hg, hh, pow_nonneg htr.le (k - 1)]
  obtain ⟨Mm, hMs, hMd, hMu⟩ :=
    exists_almost_perfect_matching hk (by positivity : 0 < γ' / 4) R h6
  have hp (e : Mm) :
      ∃ (se : ℕ) (ge : Fin se → Fin k → Fin M → V) (Ae : Fin k → P.parts),
        univ.image Ae = e.val ∧
        Function.Injective (fun p : Fin se × Fin k × Fin M ↦ ge p.1 p.2.1 p.2.2) ∧
        (∀ r i j, ge r i j ∈ (Ae i : Finset V)) ∧
        (∀ (r : Fin se) (σ : Fin k → Fin M),
          univ.image (fun i ↦ ge r i (σ i)) ∈ H.edges) ∧
        ∃ i₀ : Fin k, (#(Ae i₀ : Finset V) - se * M : ℝ) < ε * #(Ae i₀ : Finset V) := by
    obtain ⟨Ae, hi, hm⟩ := finBij (R.edge_card e.val (hMs e.property))
    obtain ⟨ha, C₁, hb, hc, he⟩ := mem_filter.mp (hMs e.property)
    obtain ⟨σ, hσ⟩ := exists_perm_of_image_eq (hb.symm ▸ (mem_powersetCard.mp ha).2)
      (hb.trans hm.symm)
    let AV (i : Fin k) : Finset V := Ae i
    have hf : AV = (fun i ↦ (C₁ i : Finset V)) ∘ σ :=
      funext fun i ↦ congrArg Subtype.val (congrFun hσ i)
    obtain ⟨se, ge, ha, hb, hc, he⟩ := exists_greedy_kpartite_packing.{u} (by omega) hM hεp
      (by positivity : 0 < γ' / 4) (by linarith) hErd H AV
      (fun i j hn ↦ P.disjoint (Ae i).property (Ae j).property (Subtype.coe_ne_coe.2 (hi.ne hn)))
      (hf ▸ hc.comp_perm σ) (by rw [hf, H.boxDensity_comp_perm]; exact he)
      (fun i ↦ (by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        have := (div_le_iff₀ hεp).mp (hce (by omega) : 2 * (T : ℝ) * Ne / ε ≤ nr)
        nlinarith [Nat.cast_nonneg (α := ℝ) Ne] : (Ne : ℝ) ≤ ε * (nr / (2 * tr))).trans
        (mul_le_mul_of_nonneg_left (hlo (Ae i)) hεp.le))
    exact ⟨se, ge, Ae, hm, ha, hb, hc, he⟩
  choose sf gf Af hAm hgi hgm hge hgc using hp
  let Idx := Σ e : Mm, Fin (sf e)
  let eI : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  refine ⟨Fintype.card Idx, fun r i j ↦ gf (eI r).1 (eI r).2 i j, ?_,
    fun r σ ↦ hge (eI r).1 (eI r).2 σ, ?_⟩
  · intro p₁ p₂ h; dsimp only at h
    have he : (eI p₁.1).1 = (eI p₂.1).1 := by_contra fun hn ↦
      disjoint_left.mp (P.disjoint (Af _ _).property (Af _ _).property
          (Subtype.coe_ne_coe.2 fun hU ↦
        disjoint_left.mp (hMd (eI p₁.1).1.property (eI p₂.1).1.property (Subtype.coe_ne_coe.2 hn))
          (hAm _ ▸ mem_image_of_mem _ (mem_univ _))
          (hU ▸ hAm _ ▸ mem_image_of_mem _ (mem_univ _))))
        (hgm _ _ _ _) (h ▸ hgm _ _ _ _)
    rcases ha : eI p₁.1 with ⟨e₁, r₁⟩; rcases hb : eI p₂.1 with ⟨e₂, r₂⟩
    rw [ha, hb] at he h; dsimp only at he h; subst he
    have := hgi e₁ (a₁ := (r₁, p₁.2.1, p₁.2.2)) (a₂ := (r₂, p₂.2.1, p₂.2.2)) h
    exact Prod.ext
      (eI.injective (by rw [ha, hb]; exact congrArg (Sigma.mk e₁) (congrArg Prod.fst this)))
      (Prod.ext (congrArg (·.2.1) this) (congrArg (·.2.2) this))
  · let unc : Finset P.parts := univ \ Mm.biUnion id
    let AV (e : Mm) (i : Fin k) : Finset V := Af e i
    let rem (e : Mm) : ℝ := (∑ i : Fin k, #(AV e i) : ℕ) - (sf e * (k * M) : ℝ)
    have ha : Fintype.card Idx = ∑ e : Mm, sf e := by simp [Idx, Fintype.card_sigma]
    have hb : n = (∑ U ∈ unc, #(U : Finset V)) + ∑ e : Mm, ∑ i : Fin k, #(AV e i) := by
      have h7 : n = ∑ U : P.parts, #(U : Finset V) := by
        dsimp [n]; rw [← card_univ, ← P.sum_card_parts, ← sum_attach]
      rw [h7, show ∑ U : P.parts, #(U : Finset V) = (∑ U ∈ unc, #(U : Finset V)) +
          ∑ U ∈ Mm.biUnion id, #(U : Finset V) by
        rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset (subset_univ _)],
        sum_biUnion hMd, ← sum_attach Mm]
      congr 1; refine sum_congr rfl fun e _ ↦ ?_
      have hi : Function.Injective (Af e) := fun i j h ↦
        (card_image_iff.mp (by rw [hAm e, R.edge_card e.val (hMs e.property)]; simp))
          (mem_univ i) (mem_univ j) h
      simp only [id_eq]; rw [← hAm e, sum_image fun _ _ _ _ h ↦ hi h]
    have hc : ∀ e : Mm, sf e * (k * M) ≤ ∑ i : Fin k, #(AV e i) := fun e ↦
      (by simp [mul_left_comm] : sf e * (k * M) = ∑ _ : Fin k, sf e * M).trans_le <|
        sum_le_sum fun i _ ↦ by
          have h := card_le_card (s := univ.image fun p : Fin (sf e) × Fin M ↦ gf e p.1 i p.2)
            fun _ hv ↦ let ⟨p, _, hp⟩ := mem_image.mp hv; hp ▸ hgm e p.1 i p.2
          rwa [card_image_of_injective _ fun ⟨a, b⟩ ⟨c, d⟩ h ↦ by
            simpa using hgi e (a₁ := (a, i, b)) (a₂ := (c, i, d)) h, card_univ,
            Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    have he : Fintype.card Idx * (k * M) ≤ n := by
      rw [hb, ha, sum_mul]; exact (sum_le_sum fun e _ ↦ hc e).trans (Nat.le_add_left _ _)
    have hf : ((∑ U ∈ unc, #(U : Finset V) : ℕ) : ℝ) ≤ εU * nr + εU * tr := by
      rw [Nat.cast_sum]
      refine (sum_le_sum fun U _ ↦ hhi U).trans ?_
      rw [sum_const, nsmul_eq_mul, show (Fintype.card P.parts : ℝ) = tr by simp [t, tr]] at *
      exact (mul_le_mul_of_nonneg_right hMu.le (by positivity)).trans_eq (by field_simp [htr.ne'])
    have hg : ∑ e : Mm, rem e ≤ ε * nr + (ε + 1) * tr := by
      have h7 : ∀ e : Mm, rem e ≤ (k : ℝ) * (ε * (nr / tr + 1) + 1) := fun e ↦ by
        obtain ⟨i₀, hi₀⟩ := hgc e
        rw [show rem e = ∑ i : Fin k, ((#(AV e i) : ℝ) - sf e * M) by
          simp only [rem, Nat.cast_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul]; ring]
        refine (sum_le_sum fun i _ ↦ ?_).trans_eq
          (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])
        have h8 : (#(AV e i) : ℝ) ≤ #(AV e i₀) + 1 := by
          exact_mod_cast (by have := hloN (Af e i₀); have := hhiN (Af e i); dsimp [AV]; omega :
            #(AV e i) ≤ #(AV e i₀) + 1)
        linarith [mul_le_mul_of_nonneg_left (hhi (Af e i₀)) hεp.le]
      have h8 : (#Mm : ℝ) * k ≤ tr := by
        have : #Mm * k ≤ t :=
          (((by simp : #Mm * k = ∑ _ ∈ Mm, k).trans
            (sum_congr rfl fun e he ↦ (R.edge_card e (hMs he)).symm)).trans
            (card_biUnion hMd).symm).trans_le (by simpa [t] using card_le_univ (Mm.biUnion id))
        dsimp [tr]; exact_mod_cast this
      refine (sum_le_sum fun e _ ↦ h7 e).trans ?_
      rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right h8 (by positivity)).trans_eq
        (by field_simp [htr.ne']; ring)
    have hh : ((n - Fintype.card Idx * (k * M) : ℕ) : ℝ) =
        ((∑ U ∈ unc, #(U : Finset V) : ℕ) : ℝ) + ∑ e : Mm, rem e := by
      rw [Nat.cast_sub he, hb, ha, sum_mul]
      simp only [rem, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, sum_sub_distrib]; ring
    have h7 : 2 * tr ≤ (ε_cov / 4) * nr := by
      linarith [(div_le_iff₀ hε_cov).mp (hce (by omega) : 8 * (T : ℝ) / ε_cov ≤ nr)]
    have h8 : εU ≤ ε_cov / 2 := min_le_left _ _
    have h9 : εU ≤ 1 / 2 := min_le_right _ _
    have h10 : ε ≤ ε_cov / 4 := (min_le_left _ _).trans (min_le_left _ _)
    change ((n - Fintype.card Idx * (k * M) : ℕ) : ℝ) ≤ ε_cov * nr
    rw [hh]; nlinarith only [hf, hg, h7, h8, h9, h10, h2, hγh, hnr, htr]

end TauCeti.UniformHypergraph
