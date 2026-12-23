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
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.Spec.Name

-- Once.LinCore.VCode.Compile.Bounds.frameless
d_frameless_10 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 -> Bool
d_frameless_10 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3742 v4
                  -> case coe v4 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3732 v5
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                       _ -> coe v1
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3744 v4
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                _ -> coe v1
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762 v2 v3
           -> case coe v3 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3732 v4
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                _ -> coe v1
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3764
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3770 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3680 v3
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Bounds.framed-in
d_framed'45'in_20 ::
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
   ()) ->
  () ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_framed'45'in_20 ~v0 ~v1 v2 v3 v4 ~v5
  = du_framed'45'in_20 v2 v3 v4
du_framed'45'in_20 ::
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 -> AgdaAny
du_framed'45'in_20 v0 v1 v2
  = case coe v1 of
      (:) v3 v4
        -> case coe v2 of
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v7 v8
               -> coe
                    du_go_46 (coe v0) (coe v3) (coe v4) (coe v7) (coe v8)
                    (coe d_frameless_10 (coe v3)) erased
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Bounds._.go
d_go_46 ::
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
   ()) ->
  () ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_go_46 ~v0 ~v1 v2 v3 v4 v5 v6 ~v7 v8 v9 ~v10
  = du_go_46 v2 v3 v4 v5 v6 v8 v9
du_go_46 ::
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
du_go_46 v0 v1 v2 v3 v4 v5 v6
  = if coe v5
      then coe du_framed'45'in_20 (coe v0) (coe v2) (coe v4)
      else coe v0 v1 v3 v6
-- Once.LinCore.VCode.Compile.Bounds.frameless-all
d_frameless'45'all_58 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_frameless'45'all_58 v0 ~v1 = du_frameless'45'all_58 v0
du_frameless'45'all_58 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_frameless'45'all_58 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
      (:) v1 v2
        -> coe du_go_74 (coe v2) (coe d_frameless_10 (coe v1)) erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Bounds._.go
d_go_74 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_go_74 ~v0 v1 ~v2 v3 v4 ~v5 = du_go_74 v1 v3 v4
du_go_74 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_go_74 v0 v1 v2
  = coe
      seq (coe v1)
      (coe
         MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v2
         (coe du_frameless'45'all_58 (coe v0)))
-- Once.LinCore.VCode.Compile.Bounds.fr-++ˡ
d_fr'45''43''43''737'_84 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fr'45''43''43''737'_84 = erased
-- Once.LinCore.VCode.Compile.Bounds._.go
d_go_100 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_100 = erased
-- Once.LinCore.VCode.Compile.Bounds.fr-if
d_fr'45'if_110 ::
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fr'45'if_110 = erased
-- Once.LinCore.VCode.Compile.Bounds.fr-++ʳ
d_fr'45''43''43''691'_124 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fr'45''43''43''691'_124 = erased
-- Once.LinCore.VCode.Compile.Bounds._.go
d_go_144 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_144 = erased
-- Once.LinCore.VCode.Compile.Bounds.Held.boundE
d_boundE_152 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Integer
d_boundE_152 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 v3 -> coe v1
      MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 v3 -> coe v0 v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Bounds.Held.regᵇ
d_reg'7495'_156 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 -> Bool
d_reg'7495'_156 ~v0 ~v1 v2 v3 = du_reg'7495'_156 v2 v3
du_reg'7495'_156 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 -> Bool
du_reg'7495'_156 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v3
           -> coe ltInt (coe v3) (coe v0)
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Bounds.Held.instrᵇ
d_instr'7495'_164 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 -> Bool
d_instr'7495'_164 v0 v1 v2 v3 v4
  = let v5 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760 v6 v7
           -> coe du_reg'7495'_156 (coe v3) (coe v7)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3764
           -> coe
                MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v1) (coe v3)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3770 v6 v7 v8
           -> coe
                MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v2) (coe v3)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3774 v6 v7
           -> coe du_reg'7495'_156 (coe v3) (coe v6)
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3776 v6
           -> case coe v6 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'bit_904 v7
                  -> coe du_reg'7495'_156 (coe v3) (coe v7)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_910 v7 v8 v9 v10 v11
                  -> coe du_reg'7495'_156 (coe v3) (coe v11)
                _ -> coe v5
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778 v6
           -> case coe v6 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3680 v7
                  -> coe
                       MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v0 v7) (coe v3)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3688 v7
                  -> coe du_reg'7495'_156 (coe v3) (coe v7)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3694 v7
                  -> coe
                       MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v0 v7) (coe v3)
                _ -> coe v5
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786 v6
           -> case coe v6 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'take_914 v7 v8
                  -> coe du_reg'7495'_156 (coe v3) (coe v7)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bump_918 v7 v8
                  -> coe du_reg'7495'_156 (coe v3) (coe v7)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_920 v7 v8
                  -> coe du_reg'7495'_156 (coe v3) (coe v7)
                _ -> coe v5
         _ -> coe v5)
-- Once.LinCore.VCode.Compile.Bounds.Held.enter
d_enter_238 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  Integer
d_enter_238 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3676 v5 v6
               -> coe d_boundE_152 (coe v0) (coe v1) (coe v5)
             _ -> coe v2
      _ -> coe v2
-- Once.LinCore.VCode.Compile.Bounds.Held.heldT
d_heldT_248 ::
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] -> Bool
d_heldT_248 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v1)
                   (coe d_enter_238 (coe v0) (coe v1) (coe v3) (coe v5)))
                (coe
                   d_instr'7495'_164 (coe v0) (coe v1) (coe v2)
                   (coe d_enter_238 (coe v0) (coe v1) (coe v3) (coe v5)) (coe v5)))
             (coe
                d_heldT_248 (coe v0) (coe v1) (coe v2)
                (coe d_enter_238 (coe v0) (coe v1) (coe v3) (coe v5)) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
