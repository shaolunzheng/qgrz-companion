import QGrzCompanion

/-! Run `lake env lean Check.lean` to see the main statements and the axioms they use. -/

open QGrzCompanion

#print Theta
#print Theta1

#check @theorem1
#check @theorem2
#check @not_modal_companion
#check @corollary3
#check @theorem4
#check @theorem5
#check @theorem6
#check @theorem7
#check @Monadic.theorem8
#check @Monadic.theorem9
#check @theorem10
#check @fl_enc_iff
#check @theorem12
#check @qint_incomplete

#print axioms theorem1
#print axioms theorem2
#print axioms not_modal_companion
#print axioms corollary3
#print axioms theorem4
#print axioms theorem5
#print axioms theorem6
#print axioms theorem7
#print axioms qlkurN_one
#print axioms qlkurAll_companion
#print axioms Monadic.theorem8
#print axioms Monadic.incompatible
#print axioms Monadic.theorem9
#print axioms theorem10
#print axioms fl_enc_iff
#print axioms qlkurAll_sub_fl
#print axioms enc_incompatible
#print axioms theorem12
#print axioms propositional_part
#print axioms qint_incomplete
#print axioms T_Theta_of_one_instance
#print axioms T_Theta1_of_one_instance
#print axioms not_qs4_Theta
#print axioms not_qgrz_lem
#print axioms Bundle.valid_of_qint
#print axioms not_valid_Drink
