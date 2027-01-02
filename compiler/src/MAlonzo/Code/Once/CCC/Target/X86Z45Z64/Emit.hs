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

module MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Emit where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Nat.Show
import qualified MAlonzo.Code.Data.String.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax
import qualified MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg

-- Once.CCC.Target.X86-64.Emit.showMem
d_showMem_10 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Mem_10 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showMem_10 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_base_12 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("(" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42 (coe v1))
                (")" :: Data.Text.Text))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_base'43'disp_14 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v2)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                ("(" :: Data.Text.Text)
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42 (coe v1))
                   (")" :: Data.Text.Text)))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_rip'43'disp_16 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v1)
             ("(%rip)" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_rip'43'label_18 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (MAlonzo.Code.Once.CCC.Label.d_thunkSym_188 (coe v1))
             ("(%rip)" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_rip'43'sym_20 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20 v1
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                ("+" :: Data.Text.Text)
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v2)
                   ("(%rip)" :: Data.Text.Text)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.Emit.showOperand
d_showOperand_26 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Operand_36 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showOperand_26 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 v1
        -> coe
             MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42 (coe v1)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mem_40 v1
        -> coe d_showMem_10 (coe v1)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("$" :: Data.Text.Text)
             (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.Emit.showCc
d_showCc_34 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Cc_22 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showCc_34 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cc'45'e_24
        -> coe ("e" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cc'45'ne_26
        -> coe ("ne" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cc'45'l_28
        -> coe ("l" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cc'45'ge_30
        -> coe ("ge" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cc'45'g_32
        -> coe ("g" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cc'45'le_34
        -> coe ("le" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.Emit.showInstr
d_showInstr_36 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showInstr_36 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    movq " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (d_showOperand_26 (coe v2))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text) (d_showOperand_26 (coe v1))))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_lea_48 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    leaq " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (d_showMem_10 (coe v2))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42
                      (coe v1))))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_add_50 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    addq " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (d_showOperand_26 (coe v2))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text) (d_showOperand_26 (coe v1))))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_sub_52 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    subq " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (d_showOperand_26 (coe v2))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text) (d_showOperand_26 (coe v1))))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_sbb_54 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    sbbq " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (d_showOperand_26 (coe v2))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text) (d_showOperand_26 (coe v1))))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imul_56 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    imulq " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (d_showOperand_26 (coe v2))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42
                      (coe v1))))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imul3_58 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    imulq $" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v3)
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42 (coe v2))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (", " :: Data.Text.Text)
                         (MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42
                            (coe v1))))))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imul1_60 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    imulq " :: Data.Text.Text)
             (MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42 (coe v1))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_sar_62 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    sarq $" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v2)
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42
                      (coe v1))))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_leax_64 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    leaq " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v5)
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   ("(" :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42 (coe v2))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         ("," :: Data.Text.Text)
                         (coe
                            MAlonzo.Code.Data.String.Base.d__'43''43'__20
                            (MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42 (coe v3))
                            (coe
                               MAlonzo.Code.Data.String.Base.d__'43''43'__20
                               ("," :: Data.Text.Text)
                               (coe
                                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                  (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v4)
                                  (coe
                                     MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                     ("), " :: Data.Text.Text)
                                     (MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42
                                        (coe v1))))))))))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_leai_66 v1 v2 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    leaq " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (d_showMem_10
                   (coe
                      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_base'43'disp_14
                      (coe v2) (coe v3)))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42
                      (coe v1))))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_clr_68 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    xorl " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg32_46
                   (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg32_46
                      (coe v1))))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cqto_70
        -> coe ("    cqto" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_idiv_72 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    idivq " :: Data.Text.Text) (d_showOperand_26 (coe v1))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_setcc_74 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    set" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (d_showCc_34 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (" " :: Data.Text.Text)
                   (MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg8_44
                      (coe v2))))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_movzb_76 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    movzbq " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg8_44 (coe v2))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text)
                   (MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42
                      (coe v1))))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cmp_78 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    cmpq " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (d_showOperand_26 (coe v2))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text) (d_showOperand_26 (coe v1))))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_test_80 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    testq " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (d_showOperand_26 (coe v2))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (", " :: Data.Text.Text) (d_showOperand_26 (coe v1))))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_jmp_82 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    jmp " :: Data.Text.Text)
             (MAlonzo.Code.Once.CCC.Label.d_labelSym_198 (coe v1))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_je_84 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    je " :: Data.Text.Text)
             (MAlonzo.Code.Once.CCC.Label.d_labelSym_198 (coe v1))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_jne_86 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    jne " :: Data.Text.Text)
             (MAlonzo.Code.Once.CCC.Label.d_labelSym_198 (coe v1))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_jcc_88 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    j" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (d_showCc_34 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (" " :: Data.Text.Text)
                   (MAlonzo.Code.Once.CCC.Label.d_labelSym_198 (coe v2))))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_call_90 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 v2
               -> coe
                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                    ("    call *" :: Data.Text.Text)
                    (MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42 (coe v2))
             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mem_40 v2
               -> coe
                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                    ("    call *" :: Data.Text.Text) (d_showMem_10 (coe v2))
             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42 v2
               -> coe
                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                    ("    call " :: Data.Text.Text)
                    (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v2)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_call'45'sym_92 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    call " :: Data.Text.Text) v1
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_call'45'l_94 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    call " :: Data.Text.Text)
             (MAlonzo.Code.Once.CCC.Label.d_labelSym_198 (coe v1))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_ret_96
        -> coe ("    ret" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_push_98 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 v2
               -> coe
                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                    ("    pushq " :: Data.Text.Text)
                    (MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42 (coe v2))
             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mem_40 v2
               -> coe
                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                    ("    pushq " :: Data.Text.Text) (d_showMem_10 (coe v2))
             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42 v2
               -> coe
                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                    ("    pushq $" :: Data.Text.Text)
                    (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v2)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_pop_100 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    popq " :: Data.Text.Text)
             (MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42 (coe v1))
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_nop_102
        -> coe ("    nop" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_ud2_104
        -> coe ("    ud2" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_syscall_106
        -> coe ("    syscall" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_jbe'45'fwd_108
        -> coe ("    jbe 1f" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_local'45'1_110
        -> coe ("1:" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_jbe'45'fwd2_112
        -> coe ("    jbe 2f" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_jb'45'fwd2_114
        -> coe ("    jb 2f" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_je'45'fwd3_116
        -> coe ("    je 3f" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_local'45'3_118
        -> coe ("3:" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_local'45'2_120
        -> coe ("2:" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_ja'45'sym_122 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    ja " :: Data.Text.Text) v1
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_jae'45'sym_124 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("    jae " :: Data.Text.Text) v1
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_label_126 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (MAlonzo.Code.Once.CCC.Label.d_labelSym_198 (coe v1))
             (":" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.Emit.instrToLine
d_instrToLine_144 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_instrToLine_144 v0
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      (d_showInstr_36 (coe v0)) ("\n" :: Data.Text.Text)
-- Once.CCC.Target.X86-64.Emit.programToText
d_programToText_148 ::
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_programToText_148
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v0 ->
            coe
              MAlonzo.Code.Data.String.Base.d__'43''43'__20
              (d_instrToLine_144 (coe v0))))
      (coe ("" :: Data.Text.Text))
