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

module MAlonzo.Code.Once.LinCore.VCode.Compile.Bounds where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.Spec.Name

-- Once.LinCore.VCode.Compile.Bounds.Held.boundE
d_boundE_16 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Integer
d_boundE_16 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 v3 -> coe v1
      MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 v3 -> coe v0 v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Bounds.Held.regᵇ
d_reg'7495'_20 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 -> Bool
d_reg'7495'_20 ~v0 ~v1 v2 v3 = du_reg'7495'_20 v2 v3
du_reg'7495'_20 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 -> Bool
du_reg'7495'_20 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v3
           -> coe ltInt (coe v3) (coe v0)
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Bounds.Held.instrᵇ
d_instr'7495'_28 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 -> Bool
d_instr'7495'_28 v0 v1 v2 v3 v4
  = let v5 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3700 v6 v7
           -> coe du_reg'7495'_20 (coe v3) (coe v7)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3704
           -> coe
                MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v1) (coe v3)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3710 v6 v7 v8
           -> coe
                MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v2) (coe v3)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3714 v6 v7
           -> coe du_reg'7495'_20 (coe v3) (coe v6)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3716 v6
           -> case coe v6 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'bit_852 v7
                  -> coe du_reg'7495'_20 (coe v3) (coe v7)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_858 v7 v8 v9 v10 v11
                  -> coe du_reg'7495'_20 (coe v3) (coe v11)
                _ -> coe v5
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718 v6
           -> case coe v6 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3620 v7
                  -> coe
                       MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v0 v7) (coe v3)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3634 v7
                  -> coe
                       MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v0 v7) (coe v3)
                _ -> coe v5
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3726 v6
           -> case coe v6 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'take_862 v7 v8
                  -> coe du_reg'7495'_20 (coe v3) (coe v7)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bump_866 v7 v8
                  -> coe du_reg'7495'_20 (coe v3) (coe v7)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_868 v7 v8
                  -> coe du_reg'7495'_20 (coe v3) (coe v7)
                _ -> coe v5
         _ -> coe v5)
-- Once.LinCore.VCode.Compile.Bounds.Held.enter
d_enter_96 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698 ->
  Integer
d_enter_96 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3718 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3616 v5 v6
               -> coe d_boundE_16 (coe v0) (coe v1) (coe v5)
             _ -> coe v2
      _ -> coe v2
-- Once.LinCore.VCode.Compile.Bounds.Held.heldT
d_heldT_106 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3698] -> Bool
d_heldT_106 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v1)
                   (coe d_enter_96 (coe v0) (coe v1) (coe v3) (coe v5)))
                (coe
                   d_instr'7495'_28 (coe v0) (coe v1) (coe v2)
                   (coe d_enter_96 (coe v0) (coe v1) (coe v3) (coe v5)) (coe v5)))
             (coe
                d_heldT_106 (coe v0) (coe v1) (coe v2)
                (coe d_enter_96 (coe v0) (coe v1) (coe v3) (coe v5)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
