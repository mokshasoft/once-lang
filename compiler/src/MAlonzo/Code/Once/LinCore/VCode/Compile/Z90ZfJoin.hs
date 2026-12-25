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
import qualified MAlonzo.Code.Once.CCC.Machine.Z90ZeroFlag

-- Once.LinCore.VCode.Compile.ZfJoin.CmpZero
d_CmpZero_10 a0 = ()
data T_CmpZero_10 = C_cz_20
-- Once.LinCore.VCode.Compile.ZfJoin.cmpZero
d_cmpZero_24 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  Maybe T_CmpZero_10
d_cmpZero_24 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3674 v3 v4 v5
                  -> case coe v3 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'cmp_890 v6 v7 v8
                         -> case coe v7 of
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v9
                                -> case coe v8 of
                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_790 v10
                                       -> case coe v10 of
                                            0 -> coe
                                                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                   (coe C_cz_20)
                                            _ -> coe v1
                                     _ -> coe v1
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.ZfJoin.zfPol
d_zfPol_34 ::
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 -> Bool -> Maybe Bool
d_zfPol_34 v0 v1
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
d_zfMk_42 ::
  Integer ->
  Maybe Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758
d_zfMk_42 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3674
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'zf_892
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v0)))
                (coe v4) (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ZfJoin.zfIf
d_zfIf_58 ::
  Bool ->
  Integer ->
  Maybe Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758
d_zfIf_58 v0 v1 v2 v3 v4
  = if coe v0
      then coe d_zfMk_42 (coe v1) (coe v2) (coe v3) (coe v4)
      else coe v4
-- Once.LinCore.VCode.Compile.ZfJoin.zfFire
d_zfFire_78 ::
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  T_CmpZero_10 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758
d_zfFire_78 v0 v1 v2 v3
  = coe
      seq (coe v3)
      (case coe v2 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778 v4
           -> case coe v4 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3674 v5 v6 v7
                  -> case coe v5 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'cmp_890 v8 v9 v10
                         -> case coe v9 of
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v11
                                -> coe
                                     d_zfIf_58
                                     (coe
                                        MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                        (coe eqInt (coe v1) (coe v11))
                                        (coe
                                           MAlonzo.Code.Once.CCC.Machine.SMCore.d_ropnds'45'fit_816
                                           (coe v0) (coe v0)
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                              (coe
                                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_790
                                                 (coe (0 :: Integer)))
                                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                     (coe v11) (coe d_zfPol_34 (coe v8) (coe v6)) (coe v7)
                                     (coe
                                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778
                                        (coe
                                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3674
                                           (coe
                                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'cmp_890
                                              (coe v8) (coe v9)
                                              (coe
                                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_790
                                                 (coe (0 :: Integer))))
                                           (coe v6) (coe v7)))
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> MAlonzo.RTE.mazUnreachableError
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Compile.ZfJoin.zfAtV
d_zfAtV_94 ::
  Bool ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  Maybe T_CmpZero_10 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758
d_zfAtV_94 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
               -> coe d_zfFire_78 (coe v0) (coe v4) (coe v2) (coe v5)
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ZfJoin.zfAt
d_zfAt_116 ::
  Bool ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758
d_zfAt_116 v0 v1 v2
  = coe
      d_zfAtV_94 (coe v0) (coe v1) (coe v2) (coe d_cmpZero_24 (coe v2))
-- Once.LinCore.VCode.Compile.ZfJoin.zfFrom
d_zfFrom_124 ::
  Bool ->
  Maybe Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_zfFrom_124 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_zfAt_116 (coe v0) (coe v1) (coe v3))
             (coe
                d_zfFrom_124 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Z90ZeroFlag.d_after_56 (coe v1)
                   (coe v3))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ZfJoin.zfJoin
d_zfJoin_138 ::
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_zfJoin_138 v0 v1
  = coe
      d_zfFrom_124 (coe v0)
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) (coe v1)
-- Once.LinCore.VCode.Compile.ZfJoin.NotCmpI
d_NotCmpI_144 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 -> ()
d_NotCmpI_144 = erased
-- Once.LinCore.VCode.Compile.ZfJoin.NotZfI
d_NotZfI_146 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 -> ()
d_NotZfI_146 = erased
