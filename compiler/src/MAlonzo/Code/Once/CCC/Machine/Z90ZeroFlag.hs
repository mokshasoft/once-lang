{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.CCC.Machine.Z90ZeroFlag where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.CCC.Machine.ZeroFlag.isGp
d_isGp_8 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 -> Bool
d_isGp_8 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v2
        -> coe eqInt (coe v0) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.ZeroFlag.sets
d_sets_18 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  Maybe Integer
d_sets_18 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3718 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_858 v3 v4 v5 v6 v7
                  -> case coe v7 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v8
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.du_zfRoot_3824
                                 (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v5))
                                 (coe
                                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_ropndLits_802 (coe v6)))
                              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v8))
                              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Machine.ZeroFlag.keeps
d_keeps_26 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_keeps_26 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702 v3 v4
           -> case coe v3 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3682 v5
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d_not_22
                       (coe d_isGp_8 (coe v0) (coe v4))
                _ -> coe v2
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v2)
-- Once.CCC.Machine.ZeroFlag.step
d_step_42 ::
  Maybe Integer ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  Maybe Integer
d_step_42 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3 -> coe v0
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe d_keeps_26 (coe v3) (coe v2)) (coe v1) (coe v0)
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.ZeroFlag.after
d_after_56 ::
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  Maybe Integer
d_after_56 v0 v1
  = coe d_step_42 (coe d_sets_18 (coe v1)) (coe v0) (coe v1)
-- Once.CCC.Machine.ZeroFlag.zfBranch
d_zfBranch_62 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54
d_zfBranch_62 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3616 v3 v4 v5
                  -> case coe v3 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'zf_840 v6
                         -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v6)
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Machine.ZeroFlag.Knows
d_Knows_66 ::
  Maybe Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 -> ()
d_Knows_66 = erased
-- Once.CCC.Machine.ZeroFlag.Guard
d_Guard_76 ::
  Maybe Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] -> ()
d_Guard_76 = erased
-- Once.CCC.Machine.ZeroFlag.ZfGuard
d_ZfGuard_86 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] -> ()
d_ZfGuard_86 = erased
-- Once.CCC.Machine.ZeroFlag.knows-any
d_knows'45'any_94 ::
  Maybe Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  AgdaAny -> AgdaAny
d_knows'45'any_94 ~v0 v1 ~v2 = du_knows'45'any_94 v1
du_knows'45'any_94 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  AgdaAny
du_knows'45'any_94 v0
  = coe seq (coe v0) (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
-- Once.CCC.Machine.ZeroFlag.after-any
d_after'45'any_108 ::
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_after'45'any_108 ~v0 v1 = du_after'45'any_108 v1
du_after'45'any_108 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_after'45'any_108 v0 = coe du_go_120 (coe d_sets_18 (coe v0))
-- Once.CCC.Machine.ZeroFlag._.go
d_go_120 ::
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  Maybe Integer -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_go_120 ~v0 ~v1 v2 = du_go_120 v2
du_go_120 ::
  Maybe Integer -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_go_120 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 erased
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.ZeroFlag.guard-any
d_guard'45'any_128 ::
  Maybe Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  AgdaAny -> AgdaAny
d_guard'45'any_128 v0 v1 v2
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      (:) v3 v4
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe du_knows'45'any_94 (coe d_zfBranch_62 (coe v3)))
                    (coe
                       du_rest_148 (coe v0) (coe v3) (coe v4) (coe v6)
                       (coe du_after'45'any_108 (coe v3)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.ZeroFlag._.rest
d_rest_148 ::
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> AgdaAny
d_rest_148 v0 v1 v2 ~v3 v4 v5 = du_rest_148 v0 v1 v2 v4 v5
du_rest_148 ::
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  AgdaAny -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> AgdaAny
du_rest_148 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v5 -> coe v3
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v5
        -> coe
             d_guard'45'any_128 (coe d_after_56 (coe v0) (coe v1)) (coe v2)
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.ZeroFlag.NoZf
d_NoZf_158 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> ()
d_NoZf_158 = erased
-- Once.CCC.Machine.ZeroFlag.knows-none
d_knows'45'none_166 ::
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_knows'45'none_166 ~v0 ~v1 ~v2 = du_knows'45'none_166
du_knows'45'none_166 :: AgdaAny
du_knows'45'none_166 = coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
-- Once.CCC.Machine.ZeroFlag.guard-++
d_guard'45''43''43'_178 ::
  Maybe Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny -> AgdaAny
d_guard'45''43''43'_178 v0 v1 v2 v3 v4
  = case coe v1 of
      []
        -> coe
             seq (coe v3) (coe d_guard'45'any_128 (coe v0) (coe v2) (coe v4))
      (:) v5 v6
        -> case coe v3 of
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v9 v10
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe du_knows'45'none_166)
                    (coe
                       d_guard'45''43''43'_178 (coe d_after_56 (coe v0) (coe v5)) (coe v6)
                       (coe v2) (coe v10) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.ZeroFlag.guard-none
d_guard'45'none_204 ::
  Maybe Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 -> AgdaAny
d_guard'45'none_204 ~v0 v1 v2 = du_guard'45'none_204 v1 v2
du_guard'45'none_204 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 -> AgdaAny
du_guard'45'none_204 v0 v1
  = case coe v0 of
      [] -> coe seq (coe v1) (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      (:) v2 v3
        -> case coe v1 of
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v6 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe du_knows'45'none_166)
                    (coe du_guard'45'none_204 (coe v3) (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.ZeroFlag.Forgets
d_Forgets_218 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> ()
d_Forgets_218 = erased
-- Once.CCC.Machine.ZeroFlag.forgets
d_forgets_228 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_forgets_228 = erased
-- Once.CCC.Machine.ZeroFlag._.go
d_go_244 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Maybe Integer ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_244 = erased
-- Once.CCC.Machine.ZeroFlag.ZfKeep
d_ZfKeep_252 a0 a1 = ()
data T_ZfKeep_252 = C_zk_260 | C_zk'45'st_268
-- Once.CCC.Machine.ZeroFlag.Known
d_Known_276 a0 a1 a2 = ()
data T_Known_276
  = C_kn'45'set_284 MAlonzo.Code.Once.CCC.Machine.SMCore.T_ZfWriter_3834 |
    C_kn'45'keep_286 T_ZfKeep_252
-- Once.CCC.Machine.ZeroFlag.just-inj
d_just'45'inj_294 ::
  () ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_just'45'inj_294 = erased
-- Once.CCC.Machine.ZeroFlag.set-view
d_set'45'view_300 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ZfWriter_3834
d_set'45'view_300 v0 ~v1 ~v2 = du_set'45'view_300 v0
du_set'45'view_300 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ZfWriter_3834
du_set'45'view_300 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3718 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_858 v2 v3 v4 v5 v6
               -> coe
                    seq (coe v6)
                    (coe
                       du_go_318
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.du_zfRoot_3824
                          (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v4))
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.d_ropndLits_802 (coe v5))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.ZeroFlag._.go
d_go_318 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ZfWriter_3834
d_go_318 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 ~v10 = du_go_318 v7
du_go_318 ::
  Bool -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_ZfWriter_3834
du_go_318 v0
  = coe
      seq (coe v0) (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_zw_3846)
-- Once.CCC.Machine.ZeroFlag.keep-view
d_keep'45'view_328 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_ZfKeep_252
d_keep'45'view_328 ~v0 v1 ~v2 = du_keep'45'view_328 v1
du_keep'45'view_328 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  T_ZfKeep_252
du_keep'45'view_328 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702 v1 v2
        -> coe seq (coe v1) (coe C_zk_260)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704 v1 v2
        -> coe C_zk'45'st_268
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.ZeroFlag._.not-f
d_not'45'f_352 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_not'45'f_352 = erased
-- Once.CCC.Machine.ZeroFlag.known
d_known_360 ::
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Known_276
d_known_360 v0 v1 ~v2 ~v3 = du_known_360 v0 v1
du_known_360 ::
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  T_Known_276
du_known_360 v0 v1
  = coe du_go_398 (coe v0) (coe v1) (coe d_sets_18 (coe v1))
-- Once.CCC.Machine.ZeroFlag._.kept
d_kept_378 ::
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Known_276
d_kept_378 ~v0 v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 = du_kept_378 v1 v5
du_kept_378 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  Bool -> T_Known_276
du_kept_378 v0 v1
  = coe
      seq (coe v1)
      (coe C_kn'45'keep_286 (coe du_keep'45'view_328 (coe v0)))
-- Once.CCC.Machine.ZeroFlag._.nothing-set
d_nothing'45'set_390 ::
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Known_276
d_nothing'45'set_390 ~v0 v1 ~v2 ~v3 v4 ~v5
  = du_nothing'45'set_390 v1 v4
du_nothing'45'set_390 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  Maybe Integer -> T_Known_276
du_nothing'45'set_390 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe du_kept_378 (coe v0) (coe d_keeps_26 (coe v2) (coe v0))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.ZeroFlag._.go
d_go_398 ::
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Known_276
d_go_398 v0 v1 ~v2 ~v3 v4 ~v5 ~v6 = du_go_398 v0 v1 v4
du_go_398 ::
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  Maybe Integer -> T_Known_276
du_go_398 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe C_kn'45'set_284 (coe du_set'45'view_300 (coe v1))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_nothing'45'set_390 (coe v1) (coe v0)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.ZeroFlag.at
d_at_412 ::
  Maybe Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer -> Maybe Integer
d_at_412 v0 v1 v2
  = case coe v2 of
      0 -> coe v0
      _ -> let v3 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (case coe v1 of
                [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                (:) v4 v5
                  -> coe
                       d_at_412 (coe d_after_56 (coe v0) (coe v4)) (coe v5) (coe v3)
                _ -> MAlonzo.RTE.mazUnreachableError)
