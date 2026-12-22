module

public import PaperLib.Combinatorics.HypergraphRegularity.TightWalkConnect

import PaperLib.Combinatorics.HypergraphRegularity.ReachabilityExpand
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Connecting Lemma for Dirac-Codegree Uniform Hypergraphs

Rödl–Ruciński–Szemerédi Connecting Lemma (`exists_many_connectors`) for `k`-uniform hypergraphs
(`k ≥ 3`) with minimum `(k - 1)`-codegree at least `(1 / 2 + γ) * |V|`.
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-- An `ℓ`-tuple `w` connecting `A` to `B` by an injective, `A, B`-disjoint tight walk. -/
def IsConnector {k ℓ : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph k V)
    (A B : Fin (k - 1) → V) (w : Fin ℓ → V) : Prop :=
  Function.Injective w ∧
  Disjoint (univ.image w) (univ.image A) ∧
  Disjoint (univ.image w) (univ.image B) ∧
  H.IsTightWalk (List.ofFn A ++ List.ofFn w ++ List.ofFn B)

/-- Characterization of `IsConnector`. -/
@[simp] theorem isConnector_iff {k ℓ : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} {A B : Fin (k - 1) → V} {w : Fin ℓ → V} :
    H.IsConnector A B w ↔
      Function.Injective w ∧
      Disjoint (univ.image w) (univ.image A) ∧
      Disjoint (univ.image w) (univ.image B) ∧
      H.IsTightWalk (List.ofFn A ++ List.ofFn w ++ List.ofFn B) :=
  Iff.rfl

/-- All length-`ℓ` connectors from `A` to `B` in `H`. -/
noncomputable def connectors {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (ℓ : ℕ) (A B : Fin (k - 1) → V) : Finset (Fin ℓ → V) :=
  (Set.toFinite {w : Fin ℓ → V | H.IsConnector A B w}).toFinset

/-- Membership characterization for `connectors`. -/
@[simp] theorem mem_connectors_iff {k ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {A B : Fin (k - 1) → V} {w : Fin ℓ → V} :
    w ∈ H.connectors ℓ A B ↔ H.IsConnector A B w :=
  Set.Finite.mem_toFinset _

/-- Connecting Lemma for `k`-uniform hypergraphs (`k ≥ 3`) with `(k - 1)`-codegree
`≥ (1 / 2 + γ) * n`. -/
theorem exists_many_connectors.{u} {k : ℕ} (hk : 3 ≤ k) {γ : ℝ} (hγ : 0 < γ) (hγ_le : γ ≤ 1 / 8) :
    ∃ (ℓ : ℕ) (c : ℝ) (N₀ : ℕ), 2 * (k - 1) ≤ ℓ ∧ 0 < c ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V),
        N₀ ≤ Fintype.card V →
        (∀ σ : Finset V, #σ = k - 1 →
          (1 / 2 + γ) * (Fintype.card V : ℝ) ≤ (H.codegree σ : ℝ)) →
        ∀ (A B : Fin (k - 1) → V), Function.Injective A → Function.Injective B →
          c * (Fintype.card V : ℝ) ^ ℓ ≤ (#(H.connectors ℓ A B) : ℝ) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 2 := ⟨k - 2, by omega⟩
  have hd : 1 ≤ d := by omega
  let α : ℝ := (1 / 2 : ℝ) ^ (d + 1)
  let αd : ℝ := (α / 2) / (4 : ℝ) ^ d
  let δ : ℝ := γ * αd / (80 * (2 : ℝ) ^ d)
  let θ : ℝ := 2 * δ / γ
  let cs : ℝ := min (δ / (2 * ((d + 1 : ℕ) : ℝ))) (min (αd / 8) (α / 8))
  let η : ℝ := min (γ / 2) (γ * cs / 2)
  have hαd : 0 < αd := by dsimp [αd, α]; positivity
  have hδ : 0 < δ := by positivity
  have hθ : 0 < θ := by positivity
  have hη : 0 < η := by dsimp [η, cs, α]; positivity
  let T := Nat.ceil (2 / δ) + 1
  let t₀ := T * (d + 1)
  let ℓ := t₀ + (d + 1) + t₀
  let M := ℓ * (ℓ + 2 * (d + 1))
  let c : ℝ := (γ / 2) * η ^ (2 * t₀) / 2
  have hc : 0 < c := by positivity
  let N₀ := max (max (Nat.ceil (8 / αd)) (Nat.ceil ((d : ℝ) * αd / θ)))
    (max (Nat.ceil ((M : ℝ) / c)) 1)
  refine ⟨ℓ, c, N₀, ?_, hc, fun {V} _ _ H hN₀ hdeg A B hA hB ↦ ?_⟩
  · have : d + 1 ≤ t₀ := Nat.le_mul_of_pos_left _ (by omega)
    change 2 * (d + 1) ≤ t₀ + (d + 1) + t₀; omega
  · classical
    let n := Fintype.card V; let N : ℝ := n; let Nd := N ^ (d + 1)
    have hV : 0 < n := by dsimp [n, N₀] at hN₀ ⊢; omega
    have hN : 0 < N := Nat.cast_pos.2 hV
    have hceil {x : ℝ} (h : Nat.ceil x ≤ N₀) : x ≤ N :=
      (Nat.le_ceil x).trans (Nat.cast_le.2 (h.trans hN₀))
    have hn1 : 8 / αd ≤ N := hceil (by dsimp [N₀]; omega)
    have hn2 : (d : ℝ) / N ≤ θ / αd := by
      rw [div_le_div_iff₀ hN hαd]
      linarith [(div_le_iff₀ hθ).1 (hceil (x := (d : ℝ) * αd / θ) (by dsimp [N₀]; omega))]
    have hn3 : (M : ℝ) / c ≤ N := hceil (by dsimp [N₀]; omega)
    have hαh : α ≤ 1 / 2 + γ / 4 := by
      linarith [pow_le_of_le_one (by positivity) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (by omega : d + 1 ≠ 0)]
    have himg {i} {L : List V} (h : i + (d + 2) ≤ L.length) :
        (univ : Finset (Fin (d + 2))).image (fun j : Fin (d + 2) ↦ L[i + j.val]'(by omega)) =
          ((L.drop i).take (d + 2)).toFinset := by
      ext x; simp only [mem_image, mem_univ, true_and, List.mem_toFinset, List.mem_iff_getElem,
        List.length_take, List.length_drop, List.getElem_take, List.getElem_drop]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.val, by omega, hj⟩, fun ⟨m, hm, hx⟩ ↦ ⟨⟨m, by omega⟩, hx⟩⟩
    have hsnoc {L : List V} {a : V} (hL : H.IsTightWalk L) (h1 : d + 1 ≤ L.length)
        (h2 : insert a (L.drop (L.length - (d + 1))).toFinset ∈ H.edges) :
        H.IsTightWalk (L ++ [a]) := by
      refine hL.append_of_suffix (isTightWalk_iff.2 fun i hi ↦ ?_) h1
      let K := L.drop (L.length - (d + 1)) ++ [a]
      have hm : K.length = d + 2 := by simp [K]; omega
      have : i = 0 := by change i + (d + 2) ≤ K.length at hi; omega
      subst this
      have h := himg (L := K) (i := 0) (by omega)
      rw [List.drop_zero, List.take_of_length_le hm.le,
        show K.toFinset = insert a (L.drop (L.length - (d + 1))).toFinset by ext; simp [K]] at h
      exact h.symm ▸ h2
    have hof (f : Fin (d + 1) → V) : List.ofFn f = List.ofFn (Fin.init f) ++ [f (Fin.last d)] := by
      conv_lhs => rw [← Fin.snoc_init_self f]; exact ofFn_snoc_eq _ _
    let I (X : Fin (d + 1) → V) := univ.filter fun τ : Fin (d + 1) → V ↦
      Function.Injective τ ∧ H.IsTightWalk (List.ofFn X ++ List.ofFn τ)
    let R X := stepReachIter H η (I X)
    let walks (X : Fin (d + 1) → V) (t : ℕ) (τ : Fin (d + 1) → V) :=
      univ.filter fun w : Fin t → V ↦ H.IsTightWalk (List.ofFn X ++ List.ofFn w ++ List.ofFn τ)
    have hadd (X : Fin (d + 1) → V) (m k : ℕ) : stepReachIter H η (R X m) k = R X (m + k) := by
      induction k with
      | zero => rfl
      | succ k ih => dsimp [R] at ih ⊢; rw [← Nat.add_assoc, stepReachIter_succ, ih]
    have hreach (X : Fin (d + 1) → V) (hX : Function.Injective X) :
        (1 / 2 + γ / 4) * Nd ≤ (#(R X t₀) : ℝ) := by
      have hblock : ∀ b : ℕ,
          min ((1 / 2 + γ / 4) * Nd) ((α + (b : ℝ) * (δ / 2)) * Nd) ≤ (#(R X (b * (d + 1))) : ℝ) :=
        fun b ↦ by
        induction b with
        | zero =>
          simp only [Nat.cast_zero, zero_mul, add_zero]
          refine (min_le_right _ _).trans ?_
          let P (r : ℕ) (w : Fin r → V) : Prop := H.IsTightWalk (List.ofFn X ++ List.ofFn w)
          have hind : ∀ r : ℕ, (N / 2) ^ r ≤ (#(univ.filter (P r)) : ℝ) := fun r ↦ by
            induction r with
            | zero =>
              simpa using (Nat.cast_le (α := ℝ)).2 (card_pos.2 ⟨Fin.elim0, mem_filter.2 ⟨mem_univ _,
                isTightWalk_iff.2 fun i hi ↦ by simp at hi; omega⟩⟩)
            | succ r ih =>
              rw [pow_succ, show (#(univ.filter (P (r + 1))) : ℝ) =
                  ∑ w : Fin r → V, (#{g ∈ univ.filter (P (r + 1)) | Fin.init g = w} : ℝ) by
                rw [card_eq_sum_card_fiberwise (f := Fin.init) (t := univ) fun _ _ ↦ mem_univ _,
                  Nat.cast_sum]]
              refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans <|
                (by rw [sum_const, nsmul_eq_mul] :
                  (#(univ.filter (P r)) : ℝ) * (N / 2) = _).trans_le <|
                  (sum_le_sum fun w hw ↦ ?_).trans
                    (sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _)
              have hw' : P r w := (mem_filter.1 hw).2
              let L := List.ofFn X ++ List.ofFn w
              have hL : L.length = d + 1 + r := by simp [L]; omega
              let σ := (L.drop r).toFinset
              have hσ : #σ = d + 1 := by
                cases r with
                | zero =>
                  rw [show σ = (List.ofFn X).toFinset by simp [σ, L],
                    List.toFinset_card_of_nodup (List.nodup_ofFn.2 hX), List.length_ofFn]
                | succ r' =>
                  change H.IsTightWalk L at hw'
                  have h1 := H.edge_card _ <| by
                    have he := (isTightWalk_iff.1 hw') r' (by omega)
                    rwa [himg (by omega), List.take_of_length_le (by simp [hL]; omega)] at he
                  have h3 : #σ ≤ d + 1 := (List.toFinset_card_le _).trans (by simp [hL])
                  have h4 := card_insert_le (L[r']'(by omega)) σ
                  dsimp [σ] at h3 h4 ⊢
                  rw [List.drop_eq_getElem_cons (by omega), List.toFinset_cons] at h1; omega
              refine le_trans (by
                  rw [H.card_codegNeighbors_eq_codegree (by omega) hσ]; nlinarith [hdeg σ hσ, hN])
                (Nat.cast_le.2 <| card_le_card_of_injOn (fun a ↦ Fin.snoc (α := fun _ ↦ V) w a)
                  (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ by simpa using congrFun h (Fin.last r)))
              refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, funext fun _ ↦ by simp [Fin.init]⟩
              dsimp [P]
              rw [show List.ofFn X ++ List.ofFn (Fin.snoc (α := fun _ ↦ V) w a) = L ++ [a] by
                rw [ofFn_snoc_eq, ← List.append_assoc]]
              exact hsnoc hw' (by omega) (by
                rw [show L.length - (d + 1) = r by omega]; exact (mem_codegNeighbors_iff.1 ha).2)
          rw [show α * Nd = (N / 2) ^ (d + 1) by dsimp [α, Nd]; rw [div_pow, div_pow]; ring]
          refine (hind (d + 1)).trans (Nat.cast_le.2 <| card_le_card fun τ hτ ↦
            mem_filter.2 ⟨mem_univ _, injective_of_insert_mem_edges (x := X (Fin.last d)) <| by
              have he := (isTightWalk_iff.1 (mem_filter.1 hτ).2) d (by simp; omega)
              rwa [himg (by simp; omega), show ((List.ofFn X ++ List.ofFn τ).drop d).take (d + 2) =
                  X (Fin.last d) :: List.ofFn τ by
                rw [hof X, List.append_assoc, List.singleton_append, List.drop_left' (by simp),
                  List.take_of_length_le (by simp)], List.toFinset_cons,
                show (List.ofFn τ).toFinset = univ.image τ by
                  ext; simp only [List.mem_toFinset, List.mem_ofFn, mem_image, mem_univ, true_and]]
                at he, (mem_filter.1 hτ).2⟩)
        | succ b ih =>
          let Fb := R X (b * (d + 1))
          have h1 : ∀ τ ∈ Fb, Function.Injective τ :=
            injective_of_mem_stepReachIter hη hV (fun _ hτ ↦ (mem_filter.1 hτ).2.1) _
          have h2 : α * Nd ≤ (#Fb : ℝ) := (le_min (by gcongr)
            (by gcongr; linarith [show 0 ≤ (b : ℝ) * (δ / 2) by positivity])).trans ih
          have h3 := stepReachIter_dichotomy hd hγ hγ_le hdeg h1 h2 rfl rfl rfl rfl rfl rfl hn1 hn2
          rw [hadd, show b * (d + 1) + (d + 1) = (b + 1) * (d + 1) by ring] at h3
          rcases h3 with h | h
          · exact (min_le_left _ _).trans
              ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans h)
          · refine le_trans ?_ h
            rcases min_le_iff.1 ih with h' | h'
            · exact (min_le_left _ _).trans (by linarith [show 0 ≤ (δ / 2) * Nd by positivity])
            · exact (min_le_right _ _).trans (by push_cast; linarith)
      have hT := hblock T
      rwa [min_eq_left (mul_le_mul_of_nonneg_right (by
        have h1 : 2 / δ ≤ T := (Nat.le_ceil _).trans
          (by exact_mod_cast (by omega : Nat.ceil (2 / δ) ≤ T))
        linarith [(div_le_iff₀ hδ).1 h1, show 0 < α by dsimp [α]; positivity])
        (by positivity))] at hT
    have hwalks (X : Fin (d + 1) → V) : ∀ t τ, τ ∈ R X t → (η * N) ^ t ≤ (#(walks X t τ) : ℝ) := by
      intro t
      induction t with
      | zero =>
        intro τ hτ
        simpa using (Nat.cast_le (α := ℝ)).2 (card_pos (s := walks X 0 τ).2 ⟨Fin.elim0,
          mem_filter.2 ⟨mem_univ _, by simpa [List.ofFn_zero] using (mem_filter.1 hτ).2.2⟩⟩)
      | succ t ih =>
        intro τ hτ
        let g (x : V) : Fin (d + 1) → V := Fin.cons x (Fin.init τ)
        let G := univ.filter fun x : V ↦ g x ∈ R X t ∧ insert x (univ.image τ) ∈ H.edges
        refine le_trans ?_ (Nat.cast_le.2 <| card_le_card_of_injOn
          (s := G.sigma fun x ↦ walks X t (g x)) (t := walks X (t + 1) τ)
          (fun p ↦ Fin.snoc (α := fun _ ↦ V) p.2 p.1) (fun p hp ↦ by
            rcases mem_sigma.1 hp with ⟨h1, h2⟩
            let L₁ := List.ofFn X ++ List.ofFn p.2 ++ List.ofFn (g p.1)
            refine mem_filter.2 ⟨mem_univ _, ?_⟩
            rw [show List.ofFn X ++ List.ofFn (Fin.snoc (α := fun _ ↦ V) p.2 p.1) ++ List.ofFn τ =
                L₁ ++ [τ (Fin.last d)] by
              simp only [L₁, g, ofFn_snoc_eq, ofFn_cons_eq, hof τ,
                List.append_assoc, List.cons_append, List.nil_append]]
            refine hsnoc (mem_filter.1 h2).2 (by simp [L₁]) ?_
            rw [List.drop_left' (by simp [L₁]; omega),
              show insert (τ (Fin.last d)) (List.ofFn (g p.1)).toFinset =
                insert p.1 (univ.image τ) by
              ext x; simp only [mem_insert, List.mem_toFinset, mem_image, mem_univ, true_and, g,
                ofFn_cons_eq, List.mem_cons, List.mem_ofFn, Fin.exists_fin_succ', Fin.init_def]
              tauto]
            exact (mem_filter.1 h1).2.2)
          (fun _ _ _ _ h ↦ Sigma.ext (by simpa using congrFun h (Fin.last t))
            (by simpa using funext fun i ↦ by simpa using congrFun h i.castSucc)))
        rw [card_sigma, Nat.cast_sum, pow_succ']
        exact ((mul_le_mul_of_nonneg_right (mem_stepReach_iff.1 hτ) (by positivity)).trans_eq
          (by rw [sum_const, nsmul_eq_mul])).trans
            (sum_le_sum fun x hx ↦ ih _ (mem_filter.1 hx).2.1)
    let FA := R A t₀
    let FB := (R (B ∘ Fin.rev) t₀).image fun τ : Fin (d + 1) → V ↦ τ ∘ Fin.rev
    have hinter : (γ / 2) * Nd ≤ (#(FA ∩ FB) : ℝ) := by
      have : (1 / 2 + γ / 4) * Nd ≤ (#FB : ℝ) := by
        rw [card_image_of_injective _ fun _ _ h ↦
          funext fun i ↦ by simpa using congrFun h (Fin.rev i)]
        exact hreach (B ∘ Fin.rev) (hB.comp Fin.rev_injective)
      have : (#(FA ∪ FB) : ℝ) ≤ Nd := by
        simpa [Nd, N, n, Fintype.card_fun] using (Nat.cast_le (α := ℝ)).2 (card_le_univ (FA ∪ FB))
      have : (#(FA ∪ FB) : ℝ) + (#(FA ∩ FB) : ℝ) = (#FA : ℝ) + (#FB : ℝ) := by
        exact_mod_cast card_union_add_card_inter FA FB
      linarith [hreach A hA]
    let W := walks A ℓ B
    have hW : 2 * c * N ^ ℓ ≤ (#W : ℝ) := by
      let j1 := joinTuple (V := V) (rfl : t₀ + (d + 1) = t₀ + (d + 1))
      let j2 := joinTuple (V := V) (rfl : t₀ + (d + 1) + t₀ = ℓ)
      refine le_trans ?_ (Nat.cast_le.2 <| card_le_card_of_injOn
        (fun p ↦ j2 (j1 p.2.1 p.1) (p.2.2 ∘ Fin.rev))
        (s := (FA ∩ FB).sigma fun τ ↦ walks A t₀ τ ×ˢ walks (B ∘ Fin.rev) t₀ (τ ∘ Fin.rev))
        (t := W) (fun p hp ↦ by
          rcases mem_sigma.1 hp with ⟨_, h⟩; rcases mem_product.1 h with ⟨h1, h2⟩
          refine mem_filter.2 ⟨mem_univ _, ?_⟩
          rw [show List.ofFn (j2 (j1 p.2.1 p.1) (p.2.2 ∘ Fin.rev)) =
              List.ofFn p.2.1 ++ List.ofFn p.1 ++ List.ofFn (p.2.2 ∘ Fin.rev)
            by simp only [j1, j2, ofFn_joinTuple_eq]]
          simpa only [List.append_assoc] using IsTightWalk.append_mid
            (L₁ := List.ofFn A ++ List.ofFn p.2.1) (M := List.ofFn p.1)
            (L₂ := List.ofFn (p.2.2 ∘ Fin.rev) ++ List.ofFn B) (mem_filter.1 h1).2
            (by simpa only [List.reverse_append, ofFn_rev_eq_reverse, List.reverse_reverse,
              List.append_assoc] using (mem_filter.1 h2).2.reverse) (by simp))
        (fun p₁ _ p₂ _ h ↦ by
          have h1 : (j1 p₁.2.1 p₁.1, p₁.2.2 ∘ Fin.rev) = (j1 p₂.2.1 p₂.1, p₂.2.2 ∘ Fin.rev) :=
            (joinTuple_equiv _).1 h
          have h2 : (p₁.2.1, p₁.1) = (p₂.2.1, p₂.1) := (joinTuple_equiv _).1 (Prod.mk.inj h1).1
          exact Sigma.ext (Prod.mk.inj h2).2 (by
            simpa using Prod.ext (Prod.mk.inj h2).1
              (funext fun i ↦ by simpa using congrFun (Prod.mk.inj h1).2 (Fin.rev i)))))
      rw [card_sigma, Nat.cast_sum, show 2 * c * N ^ ℓ =
        ((γ / 2) * Nd) * ((η * N) ^ t₀ * (η * N) ^ t₀) by
          dsimp [c, Nd, ℓ]; rw [pow_add, pow_add, two_mul, pow_add, mul_pow]; ring]
      refine ((by gcongr : _ ≤ (#(FA ∩ FB) : ℝ) * _).trans_eq
        (by rw [sum_const, nsmul_eq_mul])).trans (sum_le_sum fun τ hτ ↦ ?_)
      rcases mem_inter.1 hτ with ⟨h1, h2⟩; rcases mem_image.1 h2 with ⟨τ', h3, rfl⟩
      rw [card_product, Nat.cast_mul, show (τ' ∘ Fin.rev) ∘ Fin.rev = τ' by ext; simp]
      exact mul_le_mul (hwalks A t₀ _ h1) (hwalks (B ∘ Fin.rev) t₀ _ h3)
        (by positivity) (Nat.cast_nonneg _)
    let S := univ.image A ∪ univ.image B
    let BW := univ.biUnion fun i : Fin ℓ ↦
      univ.filter fun w : Fin ℓ → V ↦ w i ∈ (univ.erase i).image w ∪ S
    have hBW : (#BW : ℝ) ≤ c * N ^ ℓ := by
      have hBad : #BW ≤ M * n ^ (ℓ - 1) := by
        have hS : #S ≤ 2 * (d + 1) := (card_union_le _ _).trans <| by
          rw [two_mul]
          exact Nat.add_le_add (by simpa using card_image_le (f := A) (s := univ))
            (by simpa using card_image_le (f := B) (s := univ))
        refine card_biUnion_le.trans <|
          (sum_le_sum (g := fun _ ↦ (ℓ + 2 * (d + 1)) * n ^ (ℓ - 1)) fun i _ ↦ ?_).trans_eq
            (by simp [M, mul_assoc])
        let π (w : Fin ℓ → V) (k : {k : Fin ℓ // k ≠ i}) := w k.val
        rw [card_eq_sum_card_fiberwise (f := π) (t := univ) fun _ _ ↦ mem_univ _]
        refine (sum_le_sum (g := fun _ ↦ ℓ + 2 * (d + 1)) fun g _ ↦ ?_).trans_eq
          (by simp [n, Fintype.card_subtype_compl, mul_comm])
        refine (card_le_card_of_injOn (fun w ↦ w i) (t := univ.image g ∪ S) (fun w hw ↦ ?_)
          (fun w₁ h1 w₂ h2 h ↦ funext fun k ↦ if hk : k = i then hk ▸ h
            else congrFun ((mem_filter.1 h1).2.trans (mem_filter.1 h2).2.symm) ⟨k, hk⟩)).trans ?_
        · rcases mem_union.1 (mem_filter.1 (mem_filter.1 hw).1).2 with h | h
          · rcases mem_image.1 h with ⟨j, hj, hji⟩
            exact mem_union_left _ (mem_image.2 ⟨⟨j, (mem_erase.1 hj).1⟩, mem_univ _,
              (congrFun (mem_filter.1 hw).2 ⟨j, (mem_erase.1 hj).1⟩).symm.trans hji⟩)
          · exact mem_union_right _ h
        · exact (card_union_le _ _).trans <| Nat.add_le_add
            ((card_image_le (f := g)).trans (by simp [Fintype.card_subtype_compl])) hS
      have hpow : c * N ^ ℓ = N * c * N ^ (ℓ - 1) := by
        conv_lhs => rw [show ℓ = ℓ - 1 + 1 by dsimp [ℓ, t₀]; omega, pow_succ]
        ring
      rw [hpow]
      exact (by dsimp [N]; exact_mod_cast hBad : (#BW : ℝ) ≤ (M : ℝ) * N ^ (ℓ - 1)).trans
        (mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).1 hn3) (by positivity))
    have hsd : (#W : ℝ) ≤ (#(W \ BW) : ℝ) + (#BW : ℝ) := by
      exact_mod_cast (card_sdiff_add_card_inter W BW ▸
        Nat.add_le_add_left (card_le_card inter_subset_right) _)
    refine (by linarith : c * N ^ ℓ ≤ (#(W \ BW) : ℝ)).trans (Nat.cast_le.2 <| card_le_card
      fun w hw ↦ ?_)
    rcases mem_sdiff.1 hw with ⟨h1, h2⟩
    have h3 : ∀ i, w i ∉ (univ.erase i).image w ∪ S := fun i hi ↦
      h2 (mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, hi⟩⟩)
    have h4 : Disjoint (univ.image w) S := disjoint_left.2 fun _ ha hb ↦ by
      rcases mem_image.1 ha with ⟨i, _, rfl⟩; exact h3 i (mem_union_right _ hb)
    exact mem_connectors_iff.2 ⟨fun i j hij ↦ by_contra fun hne ↦
      h3 i (mem_union_left _ (mem_image.2 ⟨j, mem_erase.2 ⟨Ne.symm hne, mem_univ _⟩, hij.symm⟩)),
      h4.mono_right subset_union_left, h4.mono_right subset_union_right, (mem_filter.1 h1).2⟩

end TauCeti.UniformHypergraph
