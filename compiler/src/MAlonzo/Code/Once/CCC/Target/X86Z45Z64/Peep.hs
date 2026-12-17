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

module MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Peep where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Once.CCC.Target.Peephole
import qualified MAlonzo.Code.Once.CCC.Target.X86Z45Z64.RegSigop
import qualified MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax
import qualified MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg

-- Once.CCC.Target.X86-64.Peep.sets
d_sets_10 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44 ->
  Maybe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8
d_sets_10 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_add_50 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 v4
                  -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4)
                _ -> coe v1
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_sub_52 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 v4
                  -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4)
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Target.X86-64.Peep.tests
d_tests_18 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44 ->
  Maybe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8
d_tests_18 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cmp_76 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 v4
                  -> case coe v3 of
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42 v5
                         -> case coe v5 of
                              0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4)
                              _ -> coe v1
                       _ -> coe v1
                _ -> coe v1
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_test_78 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 v4
                  -> case coe v3 of
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 v5
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z64.RegSigop.d_eqR_12 (coe v4)
                                 (coe v5))
                              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4))
                              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Target.X86-64.Peep.zOnly
d_zOnly_28 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44 -> Bool
d_zOnly_28 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_je_82 v2
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_jne_84 v2
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_jcc_86 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cc'45'e_24
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cc'45'ne_26
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Target.X86-64.Peep.keeps
d_keeps_32 ::
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44 -> Bool
d_keeps_32 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46 v3 v4
           -> case coe v3 of
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 v5
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d_not_22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.RegSigop.d_eqR_12 (coe v5)
                          (coe v0))
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mem_40 v5
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v2
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_lea_48 v3 v4
           -> coe
                MAlonzo.Code.Data.Bool.Base.d_not_22
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.RegSigop.d_eqR_12 (coe v3)
                   (coe v0))
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_leax_64 v3 v4 v5 v6 v7
           -> coe
                MAlonzo.Code.Data.Bool.Base.d_not_22
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.RegSigop.d_eqR_12 (coe v3)
                   (coe v0))
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_leai_66 v3 v4 v5
           -> coe
                MAlonzo.Code.Data.Bool.Base.d_not_22
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.RegSigop.d_eqR_12 (coe v3)
                   (coe v0))
         _ -> coe v2)
-- Once.CCC.Target.X86-64.Peep.fuse
d_fuse_56 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44 ->
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44 ->
  Maybe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44
d_fuse_56 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_leax_64 v3 v4 v5 v6 v7
           -> case coe v1 of
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_add_50 v8 v9
                  -> case coe v8 of
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 v10
                         -> case coe v9 of
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42 v11
                                -> coe
                                     MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                     (coe
                                        MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                        (coe
                                           MAlonzo.Code.Once.CCC.Target.X86Z45Z64.RegSigop.d_eqR_12
                                           (coe v3) (coe v10))
                                        (coe
                                           ltInt (coe addInt (coe v7) (coe v11))
                                           (coe
                                              MAlonzo.Code.Once.CCC.Target.X86Z45Z64.RegSigop.d_imm32'45'bound_10)))
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                        (coe
                                           MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_leax_64
                                           (coe v3) (coe v4) (coe v5) (coe v6)
                                           (coe addInt (coe v7) (coe v11))))
                                     (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                              _ -> coe v2
                       _ -> coe v2
                _ -> coe v2
         _ -> coe v2)
-- Once.CCC.Target.X86-64.Peep.arch
d_arch_76 :: MAlonzo.Code.Once.CCC.Target.Peephole.T_PeepArch_8
d_arch_76
  = coe
      MAlonzo.Code.Once.CCC.Target.Peephole.C_constructor_42
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.RegSigop.d_eqR_12 d_sets_10
      d_tests_18 d_zOnly_28 d_keeps_32 d_fuse_56
-- Once.CCC.Target.X86-64.Peep.peep
d_peep_78 ::
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44] ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
d_peep_78
  = coe
      MAlonzo.Code.Once.CCC.Target.Peephole.d_peep_118 (coe d_arch_76)
