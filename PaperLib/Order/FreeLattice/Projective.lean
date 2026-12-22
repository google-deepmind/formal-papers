module

public import PaperLib.Order.FreeLattice.Bounded

/-!
# Projective Lattices, Retracts, and Kostinsky's Theorem

This module develops projective lattices (`Lattice.IsProjectiveLattice`), lattice retracts
(`Lattice.IsRetractOf`), the equivalence between projectivity and retracts of free lattices
(`[FJN Thm 5.1]`), Kostinsky's characterization of finitely generated projective lattices
(`Lattice.fg_isProjectiveLattice_tfae`), and positive/negative witnesses (`DiamondM3`, `Fin 3`,
`Finset (Fin 4)`).

## Main declarations

- `Lattice.IsProjectiveLattice`, `Lattice.IsRetractOf`, `Lattice.isProjectiveLattice_freeLattice`,
  `Lattice.IsProjectiveLattice.of_retract`.
- `Lattice.isProjectiveLattice_tfae`, `Lattice.fg_isProjectiveLattice_tfae`.
- `Lattice.DiamondM3`, `Lattice.exists_bounded_projective_chain`,
  `Lattice.finsetFinFour_bounded_not_projective`.

## References

* J. B. Nation, Gianluca Paolini, *Elementary properties of free lattices II: Decidability of
  the universal theory*, arXiv:2504.09128 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Lattice


/-! ### Projective Lattices, Retracts, and Kostinsky's Theorem -/

section ProjectiveLattices

universe u

/-- A lattice `L` is **projective** if for every surjective lattice homomorphism `f : M → N` and
every homomorphism `h : L → N`, there exists a lift `g : L → M` with `f.comp g = h`. -/
def IsProjectiveLattice (L : Type u) [Lattice L] : Prop :=
  ∀ (M N : Type u) [Lattice M] [Lattice N] (f : LatticeHom M N),
    Function.Surjective f → ∀ h : LatticeHom L N, ∃ g : LatticeHom L M, f.comp g = h

@[simp]
lemma isProjectiveLattice_def (L : Type u) [Lattice L] :
    IsProjectiveLattice L ↔
      ∀ (M N : Type u) [Lattice M] [Lattice N] (f : LatticeHom M N),
        Function.Surjective f → ∀ h : LatticeHom L N, ∃ g : LatticeHom L M, f.comp g = h :=
  Iff.rfl

/-- `L` is a **retract** of `K` if there exist lattice homomorphisms `f : K → L` and `g : L → K`
with `f.comp g = LatticeHom.id L`. -/
def IsRetractOf (L K : Type*) [Lattice L] [Lattice K] : Prop :=
  ∃ (f : LatticeHom K L) (g : LatticeHom L K), f.comp g = LatticeHom.id L

@[simp]
lemma isRetractOf_def (L K : Type*) [Lattice L] [Lattice K] :
    IsRetractOf L K ↔ ∃ (f : LatticeHom K L) (g : LatticeHom L K), f.comp g = LatticeHom.id L :=
  Iff.rfl

/-- Every free lattice is projective. -/
theorem isProjectiveLattice_freeLattice (α : Type u) : IsProjectiveLattice (FreeLattice α) := by
  intro M N _ _ f hf h; choose s hs using hf
  refine ⟨FreeLattice.lift (fun a ↦ s (h (FreeLattice.of a))), ?_⟩
  ext a; exact hs (h (FreeLattice.of a))

/-- A retract of a projective lattice is projective. -/
theorem IsProjectiveLattice.of_retract {L K : Type u} [Lattice L] [Lattice K]
    (hK : IsProjectiveLattice K) (hret : IsRetractOf L K) : IsProjectiveLattice L := by
  obtain ⟨r, i, hri⟩ := hret
  intro M N _ _ f hf h
  obtain ⟨g, hg⟩ := hK M N f hf (h.comp r)
  exact ⟨g.comp i, by
    rw [← LatticeHom.comp_assoc, hg, LatticeHom.comp_assoc, hri, LatticeHom.comp_id]⟩

/-- Characterization of projective lattices: for a lattice `L`, the following are equivalent:
1. `L` is projective.
2. `L` is a retract of a free lattice (`FreeLattice X` for some `X`).
3. Every surjective homomorphism `f : K → L` admits a right inverse homomorphism `g : L → K`. -/
theorem isProjectiveLattice_tfae (L : Type u) [Lattice L] :
    List.TFAE [
      IsProjectiveLattice L,
      ∃ X : Type u, IsRetractOf L (FreeLattice X),
      ∀ (K : Type u) [Lattice K] (f : LatticeHom K L),
        Function.Surjective f → ∃ g : LatticeHom L K, f.comp g = LatticeHom.id L] := by
  tfae_have 1 → 3 := fun hproj K _ f hf ↦ hproj K L f hf (LatticeHom.id L)
  tfae_have 3 → 2 := fun hsec ↦
    ⟨L, FreeLattice.lift id,
      hsec (FreeLattice L) (FreeLattice.lift id) fun x ↦ ⟨FreeLattice.of x, rfl⟩⟩
  tfae_have 2 → 1 := fun ⟨X, hret⟩ ↦ (isProjectiveLattice_freeLattice X).of_retract hret
  tfae_finish

private lemma fg_bounded_whitman_retract {L K : Type*} [Lattice L] [Lattice K]
    (hfg : IsFinitelyGenerated L) (hW : SatisfiesWhitman L)
    (f : LatticeHom K L) (hsurj : Function.Surjective f) (hub : IsUpperBoundedHom f) :
    ∃ G : ℕ → L → K,
      (∀ k : ℕ,
        (∀ a : L, f (G k a) = a) ∧
        (∀ {a b : L}, a ≤ b → G k a ≤ G k b) ∧
        (∀ a b : L, G k (a ⊓ b) = G k a ⊓ G k b) ∧
        (∀ x ∈ lowerDSet L k, ∀ (V : Finset L) (hV : V.Nonempty),
          IsJoinCover x V → G k x ≤ V.sup' hV (G k))) ∧
      (∀ {k m : ℕ} {a : L}, k ≤ m → a ∈ lowerDSet L k → G m a = G k a) := by
  classical
  choose α hα using fun a : L ↦ let ⟨w, hw⟩ := hsurj a; hub a ⟨w, hw.le⟩
  have hfα : ∀ a : L, f (α a) = a := fun a ↦
    let ⟨_, hw⟩ := hsurj a
    le_antisymm (hα a).1 ((OrderHomClass.mono f ((hα a).2 hw.le)).trans' hw.ge)
  have hα_mono : ∀ {a b : L}, a ≤ b → α a ≤ α b := fun {a b} hab ↦ (hα b).2 ((hα a).1.trans hab)
  have hα_inf : ∀ a b : L, α (a ⊓ b) = α a ⊓ α b := fun a b ↦
    le_antisymm (le_inf (hα_mono inf_le_left) (hα_mono inf_le_right))
      ((hα (a ⊓ b)).2 (show f (α a ⊓ α b) ≤ a ⊓ b by
        rw [map_inf]; exact le_inf (inf_le_left.trans (hα a).1) (inf_le_right.trans (hα b).1)))
  let F : ℕ → Finset L := fun k ↦ (lowerDSet_finite hfg k).toFinset
  let C : ℕ → L → Finset (Finset L) := fun k a ↦
    (F k).powerset.filter fun U ↦ U.Nonempty ∧ IsJoinCover a U
  have hC_mem : ∀ {k : ℕ} {a : L} {U : Finset L}, U ∈ C k a ↔
      (↑U : Set L) ⊆ lowerDSet L k ∧ U.Nonempty ∧ IsJoinCover a U := fun {k a U} ↦ by
    simp only [C, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, F,
      Set.Finite.mem_toFinset, Set.subset_def, Finset.mem_coe]
  let G : ℕ → L → K := Nat.rec α fun k Gk a ↦
    (insert (Gk a) ((C k a).attach.image fun U ↦ U.val.sup' (hC_mem.mp U.property).2.1 Gk)).inf'
      (Finset.insert_nonempty _ _) id
  have hG_le_prev : ∀ (k : ℕ) (a : L), G (k + 1) a ≤ G k a := fun k a ↦
    Finset.inf'_le id (Finset.mem_insert_self _ _)
  have hG_le_cov : ∀ {k : ℕ} {a : L} {U : Finset L} (hU : U ∈ C k a),
      G (k + 1) a ≤ U.sup' (hC_mem.mp hU).2.1 (G k) := fun hU ↦
    Finset.inf'_le id
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨_, hU⟩, Finset.mem_attach _ _, rfl⟩))
  have hG_props : ∀ k : ℕ,
      (∀ a : L, f (G k a) = a) ∧ (∀ {a b : L}, a ≤ b → G k a ≤ G k b) ∧
      (∀ a b : L, G k (a ⊓ b) = G k a ⊓ G k b) ∧
      (∀ x ∈ lowerDSet L k, ∀ (V : Finset L) (hV : V.Nonempty),
        IsJoinCover x V → G k x ≤ V.sup' hV (G k)) := by
    intro k; induction k with
    | zero =>
      refine ⟨hfα, fun hab ↦ hα_mono hab, hα_inf, fun x hx V _ hVcov ↦ ?_⟩
      by_cases htriv : ∃ v ∈ V, x ≤ v
      · obtain ⟨v, hv, hxv⟩ := htriv; exact (hα_mono hxv).trans (Finset.le_sup' (G 0) hv)
      · push Not at htriv; exact (hx V ⟨hVcov, htriv⟩).elim
    | succ k ih =>
      obtain ⟨ih_f, ih_mono, ih_inf, ih_cov⟩ := ih
      have hf_succ : ∀ a : L, f (G (k + 1) a) = a := fun a ↦ by
        refine le_antisymm ((OrderHomClass.mono f (hG_le_prev k a)).trans (ih_f a).le) ?_
        change a ≤ f (Finset.inf' _ _ id); rw [map_finset_inf']
        refine Finset.le_inf' _ _ fun y hy ↦ ?_
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (ih_f a).ge
        · obtain ⟨⟨U, hU⟩, _, rfl⟩ := Finset.mem_image.mp hy'
          have hUne := (hC_mem.mp hU).2.1
          change a ≤ f (U.sup' hUne (G k)); rw [map_finset_sup']
          exact ((isJoinCover_iff_le_sup' hUne).mp (hC_mem.mp hU).2.2).trans
            (Finset.sup'_le hUne id fun u hu ↦
              (ih_f u).ge.trans (Finset.le_sup' (fun x ↦ f (G k x)) hu))
      have hmono_succ : ∀ {a b : L}, a ≤ b → G (k + 1) a ≤ G (k + 1) b := fun {a b} hab ↦ by
        refine Finset.le_inf' _ _ fun y hy ↦ ?_
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (hG_le_prev k a).trans (ih_mono hab)
        · obtain ⟨⟨U, hU⟩, _, rfl⟩ := Finset.mem_image.mp hy'
          exact hG_le_cov (hC_mem.mpr ⟨(hC_mem.mp hU).1, (hC_mem.mp hU).2.1,
            (hC_mem.mp hU).2.2.mono_left hab⟩)
      have hinf_succ : ∀ a b : L, G (k + 1) (a ⊓ b) = G (k + 1) a ⊓ G (k + 1) b := fun a b ↦ by
        refine le_antisymm (le_inf (hmono_succ inf_le_left) (hmono_succ inf_le_right))
          (Finset.le_inf' _ _ fun y hy ↦ ?_)
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (inf_le_inf (hG_le_prev k a) (hG_le_prev k b)).trans (ih_inf a b).ge
        · obtain ⟨⟨U, hU⟩, _, rfl⟩ := Finset.mem_image.mp hy'
          have hUne := (hC_mem.mp hU).2.1
          have hle : ({a, b} : Finset L).inf' (Finset.insert_nonempty a {b}) id ≤
              U.sup' hUne id := by
            simpa using (isJoinCover_iff_le_sup' hUne).mp (hC_mem.mp hU).2.2
          rcases hW.inf'_le_sup' (Finset.insert_nonempty a {b}) hUne id id hle with
            ⟨x, hx, hxU⟩ | ⟨u, hu, hinfu⟩
          · rcases (by simpa using hx : x = a ∨ x = b) with rfl | rfl
            · exact inf_le_left.trans (hG_le_cov (hC_mem.mpr
                ⟨(hC_mem.mp hU).1, hUne, (isJoinCover_iff_le_sup' hUne).mpr hxU⟩))
            · exact inf_le_right.trans (hG_le_cov (hC_mem.mpr
                ⟨(hC_mem.mp hU).1, hUne, (isJoinCover_iff_le_sup' hUne).mpr hxU⟩))
          · exact (inf_le_inf (hG_le_prev k a) (hG_le_prev k b)).trans
              ((ih_inf a b).ge.trans ((ih_mono (by simpa using hinfu : a ⊓ b ≤ u)).trans
                (Finset.le_sup' (G k) hu)))
      have hstab : ∀ x ∈ lowerDSet L k, G (k + 1) x = G k x := fun x hx ↦
        le_antisymm (hG_le_prev k x) (Finset.le_inf' _ _ fun y hy ↦ by
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact le_rfl
          · obtain ⟨⟨U, hU⟩, _, rfl⟩ := Finset.mem_image.mp hy'
            exact ih_cov x hx U (hC_mem.mp hU).2.1 (hC_mem.mp hU).2.2)
      refine ⟨hf_succ, hmono_succ, hinf_succ, fun x hx V hV hVcov ↦ ?_⟩
      by_cases htriv : ∃ v ∈ V, x ≤ v
      · obtain ⟨v, hv, hxv⟩ := htriv; exact (hmono_succ hxv).trans (Finset.le_sup' (G (k + 1)) hv)
      · push Not at htriv
        obtain ⟨U, hUsub, hUcov, hUref⟩ := hx V ⟨hVcov, htriv⟩
        have hUne : U.Nonempty := by
          by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
          obtain ⟨v, hv⟩ := hV
          exact htriv v hv
            ((((isJoinCover_empty_iff x).mp (hempty ▸ hUcov))
              (inf_le_left (b := v))).trans inf_le_right)
        refine (hG_le_cov (hC_mem.mpr ⟨hUsub, hUne, hUcov⟩)).trans
          (Finset.sup'_le hUne _ fun u hu ↦ ?_)
        rw [← hstab u (hUsub hu)]
        obtain ⟨v, hv, huv⟩ := hUref u hu
        exact (hmono_succ huv).trans (Finset.le_sup' (G (k + 1)) hv)
  have hG_stab : ∀ {k m : ℕ} {a : L}, k ≤ m → a ∈ lowerDSet L k → G m a = G k a := by
    intro k m a hkm ha
    induction hkm with
    | refl => rfl
    | step hle ih =>
      rename_i m
      have ham : a ∈ lowerDSet L m := lowerDSet_mono L hle ha
      exact (le_antisymm (hG_le_prev m a) (Finset.le_inf' _ _ fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact le_rfl
        · obtain ⟨⟨U, hU⟩, _, rfl⟩ := Finset.mem_image.mp hy'
          exact (hG_props m).2.2.2 a ham U (hC_mem.mp hU).2.1 (hC_mem.mp hU).2.2)).trans ih
  exact ⟨G, hG_props, hG_stab⟩

private lemma isRetractOf_of_fg_bounded_whitman {L K : Type*} [Lattice L] [Lattice K]
    (hfg : IsFinitelyGenerated L) (hW : SatisfiesWhitman L) (hD_L : lowerD L = Set.univ)
    (f : LatticeHom K L) (hsurj : Function.Surjective f) (hub : IsUpperBoundedHom f) :
    IsRetractOf L K := by
  classical
  obtain ⟨G, hG_props, hG_stab⟩ := fg_bounded_whitman_retract hfg hW f hsurj hub
  let rank : L → ℕ := fun a ↦ Nat.find (mem_lowerD_iff.mp (hD_L.symm ▸ Set.mem_univ a))
  have hrank_mem : ∀ a : L, a ∈ lowerDSet L (rank a) := fun a ↦
    Nat.find_spec (mem_lowerD_iff.mp (hD_L.symm ▸ Set.mem_univ a))
  let gFun : L → K := fun a ↦ G (rank a) a
  have hg_eval : ∀ (k : ℕ) (a : L), rank a ≤ k → G k a = gFun a := fun k a hk ↦
    hG_stab hk (hrank_mem a)
  refine ⟨f, { toFun := gFun, map_sup' := fun a b ↦ ?_, map_inf' := fun a b ↦ ?_ }, by
    ext a; exact (hG_props (rank a)).1 a⟩
  · let k := max (max (rank a) (rank b)) (rank (a ⊔ b))
    have hka : rank a ≤ k := (le_max_left _ _).trans (le_max_left _ _)
    have hkb : rank b ≤ k := (le_max_right _ _).trans (le_max_left _ _)
    have hkab : rank (a ⊔ b) ≤ k := le_max_right _ _
    have hle1 : G (k + 1) (a ⊔ b) ≤ G (k + 1) a ⊔ G (k + 1) b := by
      have hsup := (hG_props (k + 1)).2.2.2 (a ⊔ b)
        (sup_mem_lowerDSet_succ
          (lowerDSet_mono L hka (hrank_mem a)) (lowerDSet_mono L hkb (hrank_mem b)))
        {a, b} (Finset.insert_nonempty a {b}) ((isJoinCover_pair_iff _ _ _).mpr le_rfl)
      have hpair : ({a, b} : Finset L).sup' (Finset.insert_nonempty a {b}) (G (k + 1)) =
          G (k + 1) a ⊔ G (k + 1) b := by
        by_cases hab : a = b
        · subst hab; simp
        · rw [Finset.sup'_insert (Finset.singleton_nonempty b)]; simp
      exact hpair ▸ hsup
    have hle2 : G (k + 1) a ⊔ G (k + 1) b ≤ G (k + 1) (a ⊔ b) :=
      sup_le ((hG_props (k + 1)).2.1 le_sup_left) ((hG_props (k + 1)).2.1 le_sup_right)
    rw [← hg_eval (k + 1) _ (hkab.trans (Nat.le_succ k)),
      ← hg_eval (k + 1) a (hka.trans (Nat.le_succ k)),
      ← hg_eval (k + 1) b (hkb.trans (Nat.le_succ k))]
    exact le_antisymm hle1 hle2
  · let k := max (max (rank a) (rank b)) (rank (a ⊓ b))
    rw [← hg_eval k a ((le_max_left _ _).trans (le_max_left _ _)),
      ← hg_eval k b ((le_max_right _ _).trans (le_max_left _ _)),
      ← hg_eval k (a ⊓ b) (le_max_right _ _)]
    exact (hG_props k).2.2.1 a b

private lemma lowerD_eq_univ_of_fg_injective_freeLattice {L X : Type*} [Lattice L]
    (hfg : IsFinitelyGenerated L) (ι : LatticeHom L (FreeLattice X)) (hι : Function.Injective ι) :
    lowerD L = Set.univ := by
  obtain ⟨s, hs⟩ := hfg
  let φ : LatticeHom (FreeLattice s) L := FreeLattice.lift (Subtype.val : s → L)
  have hcomp_lb : IsLowerBoundedHom (ι.comp φ) :=
    isLowerBoundedHom_of_lowerD_eq_univ (lowerD_freeLattice_eq_univ X)
      IsFinitelyGenerated.freeLattice (ι.comp φ)
  have hle : ∀ a b : L, ι a ≤ ι b ↔ a ≤ b := fun _ _ ↦
    (orderEmbeddingOfInjective ι hι).le_iff_le
  have hφ_lb : IsLowerBoundedHom φ := fun a ⟨u, hu⟩ ↦ by
    obtain ⟨w₀, hw₀⟩ := hcomp_lb (ι a) ⟨u, (hle a (φ u)).mpr hu⟩
    exact ⟨w₀, (hle a (φ w₀)).mp hw₀.1, fun v hv ↦ hw₀.2 ((hle a (φ v)).mpr hv)⟩
  exact lowerD_eq_univ_of_surj_lowerBoundedHom φ hs hφ_lb

/-- **Kostinsky's characterization of finitely generated projective lattices**: for a finitely
generated lattice `L`, the following are equivalent:
1. `L` is projective.
2. `L` embeds as a sublattice of a free lattice.
3. `D(L) = Set.univ`, `D^d(L) = Set.univ`, and `L` satisfies Whitman's condition `(W)`.
4. `L` is bounded and satisfies Whitman's condition `(W)`. -/
theorem fg_isProjectiveLattice_tfae {L : Type u} [Lattice L] (hfg : IsFinitelyGenerated L) :
    List.TFAE [
      IsProjectiveLattice L,
      ∃ (X : Type u) (ι : LatticeHom L (FreeLattice X)), Function.Injective ι,
      lowerD L = Set.univ ∧ upperD L = Set.univ ∧ SatisfiesWhitman L,
      IsBoundedLattice L ∧ SatisfiesWhitman L] := by
  have hlb := lowerBoundedLattice_tfae hfg
  have hub := upperBoundedLattice_tfae hfg
  have hlb23 : IsLowerBoundedLattice L ↔ lowerD L = Set.univ := hlb.out 2 3
  have hub23 : IsUpperBoundedLattice L ↔ upperD L = Set.univ := hub.out 2 3
  have hproj12 : IsProjectiveLattice L ↔ ∃ X : Type u, IsRetractOf L (FreeLattice X) :=
    (isProjectiveLattice_tfae L).out 1 2
  tfae_have 3 ↔ 4 := by rw [isBoundedLattice_def, hlb23, hub23, and_assoc]
  tfae_have 1 → 2 := fun hproj ↦ by
    obtain ⟨X, f, g, hfg_id⟩ := hproj12.mp hproj
    exact ⟨X, g, fun a b hab ↦ by
      have ha : f (g a) = a := DFunLike.congr_fun hfg_id a
      have hb : f (g b) = b := DFunLike.congr_fun hfg_id b
      exact ha.symm.trans ((congrArg f hab).trans hb)⟩
  tfae_have 2 → 3 := fun ⟨X, ι, hι⟩ ↦ by
    refine ⟨lowerD_eq_univ_of_fg_injective_freeLattice hfg ι hι, ?_,
      (freeLattice_satisfiesWhitman X).of_injective_latticeHom ι hι⟩
    rw [upperD_eq_univ_iff_lowerD_dual]
    let ιd : LatticeHom Lᵒᵈ (FreeLattice X) :=
      { toFun := fun a ↦ OrderDual.ofDual (freeLatticeDualHom X (ι (OrderDual.ofDual a)))
        map_sup' := fun a b ↦ by
          change OrderDual.ofDual
            (freeLatticeDualHom X (ι (OrderDual.ofDual a ⊓ OrderDual.ofDual b))) = _
          rw [map_inf, map_inf]; rfl
        map_inf' := fun a b ↦ by
          change OrderDual.ofDual
            (freeLatticeDualHom X (ι (OrderDual.ofDual a ⊔ OrderDual.ofDual b))) = _
          rw [map_sup, map_sup]; rfl }
    have hιd : Function.Injective ιd := fun a b hab ↦ OrderDual.toDual.injective
      (OrderDual.ofDual_inj.mp
        (hι ((freeLatticeDualHom_bijective X).1 (OrderDual.ofDual.injective hab))))
    exact lowerD_eq_univ_of_fg_injective_freeLattice hfg.dual ιd hιd
  tfae_have 4 → 1 := fun ⟨⟨hlbL, hubL⟩, hW⟩ ↦ by
    have hub12 : (∃ (X : Type) (_ : Fintype X) (f : LatticeHom (FreeLattice X) L),
        Function.Surjective f ∧ IsUpperBoundedHom f) ↔ IsUpperBoundedLattice L := hub.out 1 2
    obtain ⟨X, _, f, hsurj, hub_f⟩ := hub12.mpr hubL
    obtain ⟨r, i, hri⟩ := isRetractOf_of_fg_bounded_whitman hfg hW (hlb23.mp hlbL) f hsurj hub_f
    let φ : LatticeHom (FreeLattice (ULift.{u} X)) (FreeLattice X) := FreeLattice.map ULift.down
    let ψ : LatticeHom (FreeLattice X) (FreeLattice (ULift.{u} X)) := FreeLattice.map ULift.up
    have hφψ : φ.comp ψ = LatticeHom.id (FreeLattice X) := by ext a; rfl
    exact hproj12.mpr ⟨ULift.{u} X, r.comp φ, ψ.comp i, by
      rw [LatticeHom.comp_assoc, ← LatticeHom.comp_assoc φ ψ i, hφψ, LatticeHom.id_comp, hri]⟩
  tfae_finish

end ProjectiveLattices

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- The five-element modular diamond lattice `M₃`, consisting of `⊥`, three pairwise
incomparable atoms `a`, `b`, `c`, and `⊤`. -/
inductive DiamondM3 : Type
  | bot : DiamondM3
  | atomA : DiamondM3
  | atomB : DiamondM3
  | atomC : DiamondM3
  | top : DiamondM3
  deriving DecidableEq

namespace DiamondM3

/-- Finite enumeration of the five elements of `DiamondM3`. -/
instance : Fintype DiamondM3 where
  elems := {.bot, .atomA, .atomB, .atomC, .top}
  complete := by rintro (_ | _ | _ | _ | _) <;> decide

/-- `DiamondM3` is nontrivial (`⊥ ≠ ⊤`). -/
instance : Nontrivial DiamondM3 := ⟨⟨.bot, .top, by decide⟩⟩

/-- Order relation on `DiamondM3` as a Boolean predicate. -/
def leBool : DiamondM3 → DiamondM3 → Bool
  | .bot, _ => true
  | _, .top => true
  | a, b => decide (a = b)

/-- Modular five-element diamond lattice structure on `DiamondM3`. -/
instance : Lattice DiamondM3 where
  le a b := leBool a b = true
  sup a b := match a, b with
    | .bot, x => x
    | x, .bot => x
    | .atomA, .atomA => .atomA
    | .atomB, .atomB => .atomB
    | .atomC, .atomC => .atomC
    | _, _ => .top
  inf a b := match a, b with
    | .top, x => x
    | x, .top => x
    | .atomA, .atomA => .atomA
    | .atomB, .atomB => .atomB
    | .atomC, .atomC => .atomC
    | _, _ => .bot
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

/-- Decidable order relation `≤` on `DiamondM3`. -/
instance : DecidableRel ((· ≤ ·) : DiamondM3 → DiamondM3 → Prop) :=
  fun a b ↦ decidable_of_iff (leBool a b = true) Iff.rfl

/-- Decidable strict order relation `<` on `DiamondM3`. -/
instance : DecidableRel ((· < ·) : DiamondM3 → DiamondM3 → Prop) :=
  fun a b ↦ decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm

/-- No atom of `M₃` is sup-prime. -/
theorem not_supPrime_atomA : ¬ SupPrime DiamondM3.atomA := by
  intro h; have hle : DiamondM3.atomA ≤ DiamondM3.atomB ⊔ DiamondM3.atomC := by decide
  rcases h.2 hle with h1 | h2 <;> revert ‹_› <;> decide

private lemma supIrred_atomA : SupIrred DiamondM3.atomA :=
  ⟨fun h ↦ by have : DiamondM3.atomA ≤ .bot := h (by decide); revert this; decide,
   fun x y hxy ↦ by revert x y hxy; decide⟩

private lemma supIrred_atomB : SupIrred DiamondM3.atomB :=
  ⟨fun h ↦ by have : DiamondM3.atomB ≤ .bot := h (by decide); revert this; decide,
   fun x y hxy ↦ by revert x y hxy; decide⟩

/-- `M₃` satisfies `atomA D atomB`. -/
theorem joinDep_atomA_atomB : JoinDep DiamondM3 .atomA .atomB :=
  ⟨by decide, supIrred_atomB, .atomC, by decide, fun s hs ↦ by
    cases s with
    | bot => decide
    | atomA => exact absurd hs (by decide)
    | atomB => exact absurd hs (by decide)
    | atomC => exact absurd hs (by decide)
    | top => exact absurd hs (by decide)⟩

/-- `M₃` satisfies `atomB D atomA`. -/
theorem joinDep_atomB_atomA : JoinDep DiamondM3 .atomB .atomA :=
  ⟨by decide, supIrred_atomA, .atomC, by decide, fun s hs ↦ by
    cases s with
    | bot => decide
    | atomA => exact absurd hs (by decide)
    | atomB => exact absurd hs (by decide)
    | atomC => exact absurd hs (by decide)
    | top => exact absurd hs (by decide)⟩

/-- `M₃` fails `D(M₃) = Set.univ` (negative witness for lower boundedness). -/
theorem lowerD_diamondM3_ne_univ : lowerD DiamondM3 ≠ Set.univ := by
  intro hD
  let f : ℕ → DiamondM3 := fun n ↦ if n % 2 = 0 then .atomA else .atomB
  refine not_exists_infinite_joinDep_chain hD ⟨f, fun n ↦ ?_⟩
  by_cases hn : n % 2 = 0
  · have hn1 : (n + 1) % 2 ≠ 0 := by omega
    simp only [f, hn, ↓reduceIte, hn1]; exact joinDep_atomA_atomB
  · have hn1 : (n + 1) % 2 = 0 := by omega
    simp only [f, hn, ↓reduceIte, hn1]; exact joinDep_atomB_atomA

/-- `M₃` satisfies Whitman's condition `(W)` while failing lower boundedness and projectivity. -/
theorem satisfiesWhitman_diamondM3 : SatisfiesWhitman DiamondM3 := by
  intro a b c d h; cases a <;> cases b <;> cases c <;> cases d <;> revert h <;> decide

/-- `M₃` is finitely generated, not lower bounded, and not projective. -/
theorem not_isLowerBounded_not_isProjective_diamondM3 :
    IsFinitelyGenerated DiamondM3 ∧ ¬ IsLowerBoundedLattice DiamondM3 ∧
      ¬ IsProjectiveLattice DiamondM3 := by
  have hfg : IsFinitelyGenerated DiamondM3 := IsFinitelyGenerated.of_finite
  have h13 : IsProjectiveLattice DiamondM3 ↔
      lowerD DiamondM3 = Set.univ ∧ upperD DiamondM3 = Set.univ ∧ SatisfiesWhitman DiamondM3 :=
    (fg_isProjectiveLattice_tfae hfg).out 1 3
  exact ⟨hfg, fun hlb ↦ lowerD_diamondM3_ne_univ (((lowerBoundedLattice_tfae hfg).out 2 3).mp hlb),
    fun hproj ↦ lowerD_diamondM3_ne_univ (h13.mp hproj).1⟩

end DiamondM3

/-- Positive witness: `Fin 3` is a nontrivial bounded and projective lattice. -/
theorem exists_bounded_projective_chain :
    ∃ (L : Type) (_ : Nontrivial L) (_ : Lattice L),
      IsFinitelyGenerated L ∧ IsBoundedLattice L ∧ IsProjectiveLattice L := by
  classical
  refine ⟨Fin 3, inferInstance, inferInstance, IsFinitelyGenerated.of_finite, ?_⟩
  have hfg : IsFinitelyGenerated (Fin 3) := IsFinitelyGenerated.of_finite
  have hD : lowerD (Fin 3) = Set.univ := by
    ext x; simp only [Set.mem_univ, iff_true, mem_lowerD_iff]
    exact if h : IsMin x then ⟨1, isMin_mem_lowerDSet_one h⟩
      else ⟨0, mem_lowerDSet_zero_iff.mpr (supPrime_iff_not_isMin.mpr h)⟩
  have hDd : upperD (Fin 3) = Set.univ := by
    rw [upperD_eq_univ_iff_lowerD_dual]; ext x; simp only [Set.mem_univ, iff_true, mem_lowerD_iff]
    exact if h : IsMin x then ⟨1, isMin_mem_lowerDSet_one h⟩
      else ⟨0, mem_lowerDSet_zero_iff.mpr (supPrime_iff_not_isMin.mpr h)⟩
  have hlb : IsLowerBoundedLattice (Fin 3) := ((lowerBoundedLattice_tfae hfg).out 3 2).mp hD
  have hub : IsUpperBoundedLattice (Fin 3) := ((upperBoundedLattice_tfae hfg).out 3 2).mp hDd
  have h31 : (lowerD (Fin 3) = Set.univ ∧ upperD (Fin 3) = Set.univ ∧
      SatisfiesWhitman (Fin 3)) ↔ IsProjectiveLattice (Fin 3) :=
    (fg_isProjectiveLattice_tfae hfg).out 3 1
  exact ⟨⟨hlb, hub⟩, h31.mp ⟨hD, hDd, SatisfiesWhitman.of_linearOrder⟩⟩

private lemma lowerD_eq_univ_of_supPrime_join {L : Type*} [Lattice L]
    (hcov : ∀ x : L, ¬ IsMin x → ∃ U : Finset L, (∀ u ∈ U, SupPrime u ∧ u ≤ x) ∧ IsJoinCover x U) :
    lowerD L = Set.univ := by
  classical
  ext x; simp only [Set.mem_univ, iff_true, mem_lowerD_iff]
  by_cases hmin : IsMin x
  · exact ⟨1, isMin_mem_lowerDSet_one hmin⟩
  · obtain ⟨U, hUsp, hUcov⟩ := hcov x hmin
    refine ⟨1, fun V ⟨hVcov, _⟩ ↦ ?_⟩
    have hVne : V.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact hmin ((isJoinCover_empty_iff x).mp (hempty ▸ hVcov))
    have hex : ∀ (u : L), SupPrime u → ∀ (T : Finset L) (hT : T.Nonempty),
        u ≤ T.sup' hT id → ∃ v ∈ T, u ≤ v := by
      intro u hu T hT hle
      induction hT using Finset.Nonempty.cons_induction with
      | singleton v => exact ⟨v, Finset.mem_singleton_self v, by simpa using hle⟩
      | cons v t _ ht ih =>
        rw [Finset.sup'_cons ht] at hle
        rcases hu.2 hle with h1 | h2
        · exact ⟨v, Finset.mem_cons_self v t, h1⟩
        · obtain ⟨w, hw, hwle⟩ := ih h2; exact ⟨w, Finset.mem_cons_of_mem hw, hwle⟩
    refine ⟨U, fun u hu ↦ mem_lowerDSet_zero_iff.mpr (hUsp u hu).1, hUcov, fun u hu ↦ ?_⟩
    exact hex u (hUsp u hu).1 V hVne
      ((hUsp u hu).2.trans ((isJoinCover_iff_le_sup' hVne).mp hVcov))

/-- Negative witness: `Finset (Fin 4)` is finitely generated and bounded, but fails `(W)` and is
not projective. -/
theorem finsetFinFour_bounded_not_projective :
    IsFinitelyGenerated (Finset (Fin 4)) ∧ IsBoundedLattice (Finset (Fin 4)) ∧
      ¬ SatisfiesWhitman (Finset (Fin 4)) ∧ ¬ IsProjectiveLattice (Finset (Fin 4)) := by
  have hfg : IsFinitelyGenerated (Finset (Fin 4)) :=
    ⟨Finset.univ.powerset, fun x ↦
      ⟨FreeLattice.of ⟨x, Finset.mem_powerset.mpr (Finset.subset_univ x)⟩, rfl⟩⟩
  have hsing_sp : ∀ i : Fin 4, SupPrime ({i} : Finset (Fin 4)) := fun i ↦
    ⟨fun h ↦ by have : ({i} : Finset (Fin 4)) ⊆ ∅ := h (Finset.empty_subset _); simp at this,
     fun _ _ hab ↦ by simpa [Finset.singleton_subset_iff] using hab⟩
  have hD : lowerD (Finset (Fin 4)) = Set.univ :=
    lowerD_eq_univ_of_supPrime_join fun s hs ↦ by
      have hsne : s.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]; intro heq; subst heq; exact hs isMin_bot
      refine ⟨s.image fun i ↦ ({i} : Finset (Fin 4)), fun u hu ↦ ?_, ?_⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
        exact ⟨hsing_sp i, Finset.singleton_subset_iff.mpr hi⟩
      · rw [isJoinCover_iff_le_sup' (hsne.image _)]
        intro i hi
        have hle : ({i} : Finset (Fin 4)) ≤
            (s.image fun j ↦ ({j} : Finset (Fin 4))).sup' (hsne.image _) id :=
          Finset.le_sup' id (Finset.mem_image_of_mem _ hi)
        exact hle (Finset.mem_singleton_self i)
  have hDd : upperD (Finset (Fin 4)) = Set.univ := by
    rw [upperD_eq_univ_iff_lowerD_dual]
    let c : Fin 4 → (Finset (Fin 4))ᵒᵈ := fun i ↦ OrderDual.toDual (Finset.univ.erase i)
    have hc_sp : ∀ i : Fin 4, SupPrime (c i) := fun i ↦
      ⟨fun h ↦ (Finset.notMem_erase i Finset.univ)
          ((OrderDual.ofDual_le_ofDual.mpr (h (OrderDual.toDual_le_toDual.mpr
            (Finset.subset_univ _)))) (Finset.mem_univ i)),
       fun a b hab ↦ by
         have hsub : OrderDual.ofDual a ∩ OrderDual.ofDual b ⊆ Finset.univ.erase i :=
           OrderDual.ofDual_le_ofDual.mpr hab
         by_cases ha : i ∈ OrderDual.ofDual a
         · by_cases hb : i ∈ OrderDual.ofDual b
           · exact False.elim ((Finset.notMem_erase i _) (hsub (Finset.mem_inter.mpr ⟨ha, hb⟩)))
           · exact Or.inr (OrderDual.toDual_le_toDual.mpr fun j hj ↦
               Finset.mem_erase.mpr ⟨fun hji ↦ hb (hji ▸ hj), Finset.mem_univ j⟩)
         · exact Or.inl (OrderDual.toDual_le_toDual.mpr fun j hj ↦
             Finset.mem_erase.mpr ⟨fun hji ↦ ha (hji ▸ hj), Finset.mem_univ j⟩)⟩
    refine lowerD_eq_univ_of_supPrime_join fun p hp ↦ ?_
    let s : Finset (Fin 4) := Finset.univ \ OrderDual.ofDual p
    have hsne : s.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]; intro heq; apply hp
      have htop : OrderDual.ofDual p = Finset.univ := by
        ext j; simp only [Finset.mem_univ, iff_true]; by_contra hj
        exact Finset.notMem_empty j (heq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
      intro q _
      refine OrderDual.ofDual_le_ofDual.mp ?_
      change OrderDual.ofDual q ⊆ OrderDual.ofDual p
      rw [htop]
      exact Finset.subset_univ _
    refine ⟨s.image c, fun u hu ↦ ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      refine ⟨hc_sp i, OrderDual.toDual_le_toDual.mpr fun j hj ↦ ?_⟩
      by_contra hji
      exact (Finset.mem_sdiff.mp hi).2 (by
        have heq : j = i := by
          by_contra hne; exact hji (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
        exact heq ▸ hj)
    · rw [isJoinCover_iff_le_sup' (hsne.image c)]
      change OrderDual.ofDual ((s.image c).sup' (hsne.image c) id) ≤ OrderDual.ofDual p
      intro j hj
      by_contra hjp
      have hc_le : c j ≤ (s.image c).sup' (hsne.image c) id :=
        Finset.le_sup' id
          (Finset.mem_image_of_mem c (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjp⟩))
      exact (Finset.notMem_erase j Finset.univ) ((OrderDual.ofDual_le_ofDual.mpr hc_le) hj)
  have h13 : IsProjectiveLattice (Finset (Fin 4)) ↔
      lowerD (Finset (Fin 4)) = Set.univ ∧ upperD (Finset (Fin 4)) = Set.univ ∧
        SatisfiesWhitman (Finset (Fin 4)) := (fg_isProjectiveLattice_tfae hfg).out 1 3
  exact ⟨hfg, ⟨((lowerBoundedLattice_tfae hfg).out 3 2).mp hD,
      ((upperBoundedLattice_tfae hfg).out 3 2).mp hDd⟩,
    not_satisfiesWhitman_finset_fin_four, fun hproj ↦
      not_satisfiesWhitman_finset_fin_four (h13.mp hproj).2.2⟩

end Witnesses

end Lattice
