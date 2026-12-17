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

module MAlonzo.Code.Once.LinCore.VCode.Compile.Z90ZfJoin where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Once.Arith.CmpOp
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.VCode.Compile.ZfJoin.SigInto
d_SigInto_10 a0 = ()
data T_SigInto_10 = C_si'45'gp_22
-- Once.LinCore.VCode.Compile.ZfJoin.sigInto
d_sigInto_26 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  Maybe T_SigInto_10
d_sigInto_26 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3716 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_858 v3 v4 v5 v6 v7
                  -> case coe v7 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v8
                         -> coe
                              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_si'45'gp_22)
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.ZfJoin.CmpZero
d_CmpZero_34 a0 = ()
data T_CmpZero_34 = C_cz_44
-- Once.LinCore.VCode.Compile.ZfJoin.cmpZero
d_cmpZero_48 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  Maybe T_CmpZero_34
d_cmpZero_48 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3614 v3 v4 v5
                  -> case coe v3 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'cmp_838 v6 v7 v8
                         -> case coe v7 of
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v9
                                -> case coe v8 of
                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_790 v10
                                       -> case coe v10 of
                                            0 -> coe
                                                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                   (coe C_cz_44)
                                            _ -> coe v1
                                     _ -> coe v1
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.ZfJoin.zfPol
d_zfPol_58 ::
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 -> Bool -> Maybe Bool
d_zfPol_58 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.Arith.CmpOp.C_c'45'eq_16
           -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
         MAlonzo.Code.Once.Arith.CmpOp.C_c'45'ne_18
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe v1))
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.ZfJoin.zfMk
d_zfMk_66 ::
  Integer ->
  Maybe Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698
d_zfMk_66 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3614
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'zf_840
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v0)))
                (coe v4) (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ZfJoin.zfIf
d_zfIf_82 ::
  Bool ->
  Integer ->
  Maybe Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698
d_zfIf_82 v0 v1 v2 v3 v4
  = if coe v0
      then coe d_zfMk_66 (coe v1) (coe v2) (coe v3) (coe v4)
      else coe v4
-- Once.LinCore.VCode.Compile.ZfJoin.zfFire
d_zfFire_104 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  T_SigInto_10 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  T_CmpZero_34 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698
d_zfFire_104 v0 v1 v2 v3 v4
  = coe
      seq (coe v2)
      (case coe v1 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3716 v5
           -> case coe v5 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_858 v6 v7 v8 v9 v10
                  -> case coe v10 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v11
                         -> coe
                              seq (coe v4)
                              (case coe v3 of
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718 v12
                                   -> case coe v12 of
                                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3614 v13 v14 v15
                                          -> case coe v13 of
                                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'cmp_838 v16 v17 v18
                                                 -> case coe v17 of
                                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v19
                                                        -> coe
                                                             d_zfIf_82
                                                             (coe
                                                                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                                                (coe eqInt (coe v11) (coe v19))
                                                                (coe
                                                                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                                                   (coe
                                                                      MAlonzo.Code.Once.CCC.Machine.SMCore.du_zfRoot_3804
                                                                      (coe
                                                                         MAlonzo.Code.Once.SigOp.Info.d_sem_118
                                                                         (coe v8)))
                                                                   (coe
                                                                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ropnds'45'fit_816
                                                                      (coe v0)
                                                                      (coe
                                                                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                         (coe
                                                                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_790
                                                                            (coe (0 :: Integer)))
                                                                         (coe
                                                                            MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
                                                             (coe v19)
                                                             (coe d_zfPol_58 (coe v16) (coe v14))
                                                             (coe v15)
                                                             (coe
                                                                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718
                                                                (coe
                                                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3614
                                                                   (coe
                                                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'cmp_838
                                                                      (coe v16) (coe v17)
                                                                      (coe
                                                                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_790
                                                                         (coe (0 :: Integer))))
                                                                   (coe v14) (coe v15)))
                                                      _ -> MAlonzo.RTE.mazUnreachableError
                                               _ -> MAlonzo.RTE.mazUnreachableError
                                        _ -> MAlonzo.RTE.mazUnreachableError
                                 _ -> MAlonzo.RTE.mazUnreachableError)
                       _ -> MAlonzo.RTE.mazUnreachableError
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Compile.ZfJoin.zfAtV
d_zfAtV_126 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  Maybe T_SigInto_10 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  Maybe T_CmpZero_34 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698
d_zfAtV_126 v0 v1 v2 v3 v4
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
               -> coe d_zfFire_104 (coe v0) (coe v1) (coe v5) (coe v3) (coe v6)
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ZfJoin.zfAt
d_zfAt_148 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698
d_zfAt_148 v0 v1 v2
  = coe
      d_zfAtV_126 (coe v0) (coe v1) (coe d_sigInto_26 (coe v1)) (coe v2)
      (coe d_cmpZero_48 (coe v2))
-- Once.LinCore.VCode.Compile.ZfJoin.zfNext
d_zfNext_156 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_zfNext_156 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_zfAt_148 (coe v0) (coe v1) (coe v3))
             (coe d_zfNext_156 (coe v0) (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ZfJoin.zfJoin
d_zfJoin_170 ::
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698]
d_zfJoin_170 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe d_zfNext_156 (coe v0) (coe v2) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ZfJoin.NotCmpI
d_NotCmpI_180 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 -> ()
d_NotCmpI_180 = erased
-- Once.LinCore.VCode.Compile.ZfJoin.NotZfI
d_NotZfI_182 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 -> ()
d_NotZfI_182 = erased
