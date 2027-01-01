namespace Vaults.Approvers

-- The approval keys named in the owner record. Role 1 is the owner, 2 is
-- membership and 6 is independent. Recovery key 0 means none.
structure Registry where
  roles : List (Nat × Nat)
  recovery : Nat
  retired : List Nat
deriving DecidableEq

def Registry.keys (s : Registry) : List Nat := s.roles.map (·.2)

structure Request where
  old : Nat
  new : Nat
  signers : List Nat -- keys that signed this exact plan

-- Only the two strongest roles besides the owner may vouch for a new key.
-- Otherwise a key trusted with one small job could take over the rest.
abbrev Vouches (s : Registry) (q : Request) (k : Nat) : Prop :=
  ((2, k) ∈ s.roles ∨ (6, k) ∈ s.roles) ∧ (1, k) ∉ s.roles ∧ k ≠ q.old
abbrev Vouched (s : Registry) (q : Request) : Prop := ∃ k ∈ q.signers, Vouches s q k
abbrev Recovers (s : Registry) (q : Request) : Prop :=
  s.recovery ≠ 0 ∧ s.recovery ∈ q.signers ∧ s.recovery ∉ s.keys
abbrev Owned (s : Registry) (q : Request) : Prop := ∃ k ∈ q.signers, (1, k) ∈ s.roles ∧ k ≠ q.old

abbrev Allowed (s : Registry) (q : Request) : Prop :=
  q.old ∈ s.keys ∧ q.new ∈ q.signers ∧ q.new ∉ s.keys ∧ q.new ∉ s.retired ∧ q.new ≠ s.recovery ∧
  ((1, q.old) ∈ s.roles → Recovers s q ∧ Vouched s q) ∧
  ((1, q.old) ∉ s.roles → Owned s q ∧ (Vouched s q ∨ Recovers s q))

instance : Decidable (Vouches s q k) := by unfold Vouches; infer_instance
instance : Decidable (Vouched s q) := by unfold Vouched; infer_instance
instance : Decidable (Recovers s q) := by unfold Recovers; infer_instance
instance : Decidable (Owned s q) := by unfold Owned; infer_instance
instance : Decidable (Allowed s q) := by unfold Allowed; infer_instance

def swap (old new : Nat) (x : Nat × Nat) : Nat × Nat := (x.1, if x.2 = old then new else x.2)

def step (s : Registry) (q : Request) : Registry :=
  if Allowed s q then
    {s with roles := s.roles.map (swap q.old q.new), retired := q.old :: s.retired}
  else s

variable {s : Registry} {q : Request}

theorem inKeys {r k : Nat} (h : (r, k) ∈ s.roles) : k ∈ s.keys :=
  List.mem_map.mpr ⟨_, h, rfl⟩

-- Two different existing keys must agree. The lost and new keys do not count.
theorem needsTwo (ok : Allowed s q) : ∃ a ∈ q.signers, ∃ b ∈ q.signers, a ≠ b ∧
    (a ∈ s.keys ∨ a = s.recovery) ∧ (b ∈ s.keys ∨ b = s.recovery) ∧
    a ≠ q.old ∧ b ≠ q.old ∧ a ≠ q.new ∧ b ≠ q.new := by
  obtain ⟨old, _, fresh, _, notCode, owner, rest⟩ := ok
  have known {k : Nat} (h : k ∈ s.keys) : k ≠ q.new := fun e => fresh (e ▸ h)
  have vouchKey {k : Nat} (h : Vouches s q k) : k ∈ s.keys := h.1.elim inKeys inKeys
  by_cases lost : (1, q.old) ∈ s.roles
  · obtain ⟨⟨_, signed, apart⟩, k, sk, v⟩ := owner lost
    exact ⟨s.recovery, signed, k, sk, fun e => apart (e ▸ vouchKey v), .inr rfl,
      .inl (vouchKey v), fun e => apart (e ▸ old), v.2.2, notCode.symm, known (vouchKey v)⟩
  · obtain ⟨⟨o, so, isOwner, ne⟩, ⟨k, sk, v⟩ | ⟨_, signed, apart⟩⟩ := rest lost
    · exact ⟨o, so, k, sk, fun e => v.2.1 (e ▸ isOwner), .inl (inKeys isOwner),
        .inl (vouchKey v), ne, v.2.2, known (inKeys isOwner), known (vouchKey v)⟩
    · exact ⟨o, so, s.recovery, signed, fun e => apart (e ▸ inKeys isOwner), .inl (inKeys isOwner),
        .inr rfl, ne, fun e => apart (e ▸ old), known (inKeys isOwner), notCode.symm⟩

theorem replaced (ok : Allowed s q) : q.old ∉ (step s q).keys ∧ q.old ∈ (step s q).retired := by
  have ne : q.new ≠ q.old := fun e => ok.2.2.1 (e ▸ ok.1)
  rw [step, if_pos ok]
  refine ⟨?_, by simp⟩
  simp only [Registry.keys, List.map_map, List.mem_map, Function.comp, swap, not_exists, not_and]
  intro x _
  split
  · exact ne
  · assumption

-- The new key takes the lost key's roles and no others.
theorem othersKept (ok : Allowed s q) {role k : Nat} (other : k ≠ q.old) (notNew : k ≠ q.new) :
    (role, k) ∈ (step s q).roles ↔ (role, k) ∈ s.roles := by
  rw [step, if_pos ok]
  simp only [List.mem_map, swap, Prod.mk.injEq]
  constructor
  · rintro ⟨x, member, rfl, eq⟩
    split at eq
    · exact absurd eq.symm notNew
    · exact eq ▸ member
  · intro h
    exact ⟨_, h, rfl, by simp [other]⟩

theorem sameRoles (ok : Allowed s q) {role : Nat} :
    (role, q.new) ∈ (step s q).roles ↔ (role, q.old) ∈ s.roles := by
  rw [step, if_pos ok]
  simp only [List.mem_map, swap, Prod.mk.injEq]
  constructor
  · rintro ⟨x, member, rfl, eq⟩
    split at eq
    · rename_i same; exact same ▸ member
    · exact absurd (List.mem_map.mpr ⟨x, member, eq⟩) ok.2.2.1
  · intro h
    exact ⟨_, h, rfl, by simp⟩

-- A thief who finds the lost key later can never bring it back.
theorem lostStaysLost {k : Nat} (gone : k ∉ s.keys) (retired : k ∈ s.retired) (qs : List Request) :
    k ∉ (qs.foldl step s).keys ∧ k ∈ (qs.foldl step s).retired := by
  induction qs generalizing s with
  | nil => exact ⟨gone, retired⟩
  | cons q qs ih =>
    apply ih
    · by_cases ok : Allowed s q
      · have ne : k ≠ q.new := fun e => ok.2.2.2.1 (e ▸ retired)
        rw [step, if_pos ok]
        simp only [Registry.keys, List.map_map, List.mem_map, Function.comp, swap, not_exists, not_and]
        intro x member
        split
        · exact ne.symm
        · exact fun e => gone (List.mem_map.mpr ⟨x, member, e⟩)
      · rwa [step, if_neg ok]
    · unfold step; split
      · exact List.mem_cons_of_mem _ retired
      · exact retired

-- Owner 1 holds role 1, key 2 every other role except 8, and outsider 3 role 8.
def plain : Registry := ⟨[(1,1),(2,2),(3,2),(4,2),(5,2),(6,2),(7,2),(8,3),(9,2)], 9, []⟩
def split : Registry := ⟨[(1,1),(2,2),(5,5),(6,6)], 0, []⟩
example : Allowed plain ⟨3, 7, [1,2,7]⟩ := by decide
example : Allowed plain ⟨2, 7, [1,9,7]⟩ := by decide
example : Allowed plain ⟨1, 7, [9,2,7]⟩ := by decide
example : ¬ Allowed plain ⟨2, 7, [1,7]⟩ := by decide      -- the owner key alone
example : ¬ Allowed plain ⟨2, 7, [1,2,7]⟩ := by decide    -- the lost key vouches for itself
example : ¬ Allowed plain ⟨2, 7, [1,3,7]⟩ := by decide    -- the old register's operator
example : ¬ Allowed plain ⟨1, 7, [2,7]⟩ := by decide      -- owner key taken without recovery
example : ¬ Allowed plain ⟨1, 7, [9,7]⟩ := by decide      -- recovery key alone
example : ¬ Allowed plain ⟨2, 7, [1,9]⟩ := by decide      -- nobody holds the new key
example : ¬ Allowed plain ⟨3, 2, [1,2]⟩ := by decide      -- one key ends up with more roles
example : ¬ Allowed split ⟨2, 7, [1,5,7]⟩ := by decide    -- a key trusted only with losses
example : Allowed split ⟨2, 7, [1,6,7]⟩ := by decide
example : ¬ Allowed split ⟨1, 7, [2,6,7]⟩ := by decide    -- no recovery was set up

-- Action 14. The lists describe keys whose signatures on this exact plan
-- have already been checked. Recovery verification is a separate predicate,
-- since the recovery authority may itself require several trustees.
structure RolePlan where
  proposed : List (Nat × Nat)
  authorizers : List Nat
  acceptances : List Nat
  recoveryVerified : Bool

def RolePlan.result (p : RolePlan) (s : Registry) : Registry :=
  let remaining := p.proposed.map (·.2)
  {s with
    roles := p.proposed
    retired := s.retired ++ (s.keys.filter fun k => !remaining.contains k).eraseDups}

structure RolesAllowed (s : Registry) (p : RolePlan) : Prop where
  owner : ∃ o ∈ p.authorizers, (1, o) ∈ s.roles ∧ (1, o) ∈ p.proposed
  unique : ∀ r a b, (r, a) ∈ p.proposed → (r, b) ∈ p.proposed → a = b
  second : p.recoveryVerified = true ∨ ∃ k ∈ p.authorizers,
    ((2, k) ∈ s.roles ∨ (6, k) ∈ s.roles) ∧ (1, k) ∉ s.roles
  eligible : ∀ r k, (r, k) ∈ p.proposed → k ∉ s.retired
  grant : ∀ r k, (r, k) ∈ p.proposed → (r, k) ∉ s.roles →
    k ∈ p.acceptances ∧ k ∉ p.authorizers

variable {p : RolePlan}

theorem keepsOwner (ok : RolesAllowed s p) :
    ∃ o ∈ p.authorizers, (1, o) ∈ s.roles ∧ ∀ k, (1, k) ∈ (p.result s).roles ↔ k = o := by
  obtain ⟨o, signed, old, kept⟩ := ok.owner
  exact ⟨o, signed, old, fun k => ⟨fun h => ok.unique 1 k o h kept, fun e => e.symm ▸ kept⟩⟩

theorem currentKeysAuthorize (ok : RolesAllowed s p) (h : p.recoveryVerified = false) :
    ∃ o ∈ p.authorizers, ∃ k ∈ p.authorizers, o ≠ k ∧ o ∈ s.keys ∧ k ∈ s.keys := by
  obtain ⟨o, signed, old, _⟩ := ok.owner
  obtain ⟨k, other, role, separate⟩ := ok.second.resolve_left (by simp [h])
  exact ⟨o, signed, k, other, fun e => separate (e ▸ old), inKeys old, role.elim inKeys inKeys⟩

theorem noSelfGrant (ok : RolesAllowed s p) {r k : Nat}
    (now : (r, k) ∈ (p.result s).roles) (newRole : (r, k) ∉ s.roles) :
    k ∈ p.acceptances ∧ k ∉ p.authorizers := ok.grant r k now newRole

theorem retiresLastRole {k : Nat} (old : k ∈ s.keys) (gone : k ∉ (p.result s).keys) :
    k ∈ (p.result s).retired := by
  change k ∉ p.proposed.map (·.2) at gone
  simp [RolePlan.result, old, gone]

theorem retiredCannotReturn (ok : RolesAllowed s p) {k : Nat} (gone : k ∈ s.retired) :
    k ∉ (p.result s).keys ∧ k ∈ (p.result s).retired := by
  constructor
  · intro present
    obtain ⟨⟨r, d⟩, member, eq⟩ := List.mem_map.mp present
    change d = k at eq
    exact ok.eligible r d member (eq.symm ▸ gone)
  · exact List.mem_append_left _ gone

end Vaults.Approvers
