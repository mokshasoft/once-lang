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

module MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Peephole where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.String.Properties
import qualified MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax
import qualified MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg

-- Once.CCC.Target.X86-64.Peephole.sameR
d_sameR_10 ::
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 -> Bool
d_sameR_10 v0 v1
  = coe
      MAlonzo.Code.Data.String.Properties.d__'61''61'__86
      (coe
         MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42 (coe v0))
      (coe
         MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42 (coe v1))
-- Once.CCC.Target.X86-64.Peephole.setsZ
d_setsZ_16 ::
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44 -> Bool
d_setsZ_16 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_add_50 v3 v4
           -> case coe v3 of
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 v5
                  -> coe d_sameR_10 (coe v0) (coe v5)
                _ -> coe v2
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_sub_52 v3 v4
           -> case coe v3 of
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 v5
                  -> coe d_sameR_10 (coe v0) (coe v5)
                _ -> coe v2
         _ -> coe v2)
-- Once.CCC.Target.X86-64.Peephole.zOnly
d_zOnly_30 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44 -> Bool
d_zOnly_30 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_je_80 v2
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_jne_82 v2
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_jcc_84 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cc'45'e_24
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cc'45'ne_26
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Target.X86-64.Peephole.isZero
d_isZero_34 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Operand_36 -> Bool
d_isZero_34 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42 v2
           -> case coe v2 of
                0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Target.X86-64.Peephole.peepW
d_peepW_38 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44] ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
d_peepW_38 v0 v1
  = case coe v1 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v1)
      (:) v2 v3
        -> let v4
                 = coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
                     (coe d_peepW_38 (coe v2) (coe v3)) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cmp_74 v5 v6
                  -> case coe v5 of
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 v7
                         -> case coe v3 of
                              (:) v8 v9
                                -> coe
                                     MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                     (coe
                                        MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                        (coe d_setsZ_16 (coe v7) (coe v0))
                                        (coe
                                           MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                           (coe d_isZero_34 (coe v6)) (coe d_zOnly_30 (coe v8))))
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
                                        (coe d_peepW_38 (coe v8) (coe v9)))
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
                                        (coe d_peepW_38 (coe v2) (coe v3)))
                              _ -> coe v4
                       _ -> coe v4
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_test_76 v5 v6
                  -> case coe v5 of
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 v7
                         -> case coe v6 of
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 v8
                                -> case coe v3 of
                                     (:) v9 v10
                                       -> coe
                                            MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                            (coe
                                               MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                               (coe d_setsZ_16 (coe v7) (coe v0))
                                               (coe
                                                  MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                                  (coe d_sameR_10 (coe v7) (coe v8))
                                                  (coe d_zOnly_30 (coe v9))))
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
                                               (coe d_peepW_38 (coe v9) (coe v10)))
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
                                               (coe d_peepW_38 (coe v2) (coe v3)))
                                     _ -> coe v4
                              _ -> coe v4
                       _ -> coe v4
                _ -> coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.Peephole.peep
d_peep_68 ::
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44] ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
d_peep_68 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2 -> coe d_peepW_38 (coe v1) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
