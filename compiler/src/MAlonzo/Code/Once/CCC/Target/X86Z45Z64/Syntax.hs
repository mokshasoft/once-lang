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

module MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg

-- Once.CCC.Target.X86-64.Syntax.Mem
d_Mem_10 = ()
data T_Mem_10
  = C_base_12 MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 |
    C_base'43'disp_14 MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8
                      Integer |
    C_rip'43'disp_16 Integer |
    C_rip'43'label_18 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_rip'43'sym_20 MAlonzo.Code.Agda.Builtin.String.T_String_6 Integer
-- Once.CCC.Target.X86-64.Syntax.Cc
d_Cc_22 = ()
data T_Cc_22
  = C_cc'45'e_24 | C_cc'45'ne_26 | C_cc'45'l_28 | C_cc'45'ge_30 |
    C_cc'45'g_32 | C_cc'45'le_34
-- Once.CCC.Target.X86-64.Syntax.Operand
d_Operand_36 = ()
data T_Operand_36
  = C_reg_38 MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 |
    C_mem_40 T_Mem_10 | C_imm_42 Integer
-- Once.CCC.Target.X86-64.Syntax.Instr
d_Instr_44 = ()
data T_Instr_44
  = C_mov_46 T_Operand_36 T_Operand_36 |
    C_lea_48 MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8
             T_Mem_10 |
    C_add_50 T_Operand_36 T_Operand_36 |
    C_sub_52 T_Operand_36 T_Operand_36 |
    C_sbb_54 T_Operand_36 T_Operand_36 |
    C_imul_56 MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8
              T_Operand_36 |
    C_imul3_58 MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8
               MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 Integer |
    C_imul1_60 MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 |
    C_sar_62 MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8
             Integer |
    C_leax_64 MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8
              MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8
              MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 Integer
              Integer |
    C_cqto_66 | C_idiv_68 T_Operand_36 |
    C_setcc_70 T_Cc_22
               MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 |
    C_movzb_72 MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8
               MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 |
    C_cmp_74 T_Operand_36 T_Operand_36 |
    C_test_76 T_Operand_36 T_Operand_36 |
    C_jmp_78 MAlonzo.Code.Once.CCC.Label.T_Label_28 |
    C_je_80 MAlonzo.Code.Once.CCC.Label.T_Label_28 |
    C_jne_82 MAlonzo.Code.Once.CCC.Label.T_Label_28 |
    C_jcc_84 T_Cc_22 MAlonzo.Code.Once.CCC.Label.T_Label_28 |
    C_call_86 T_Operand_36 |
    C_call'45'sym_88 MAlonzo.Code.Agda.Builtin.String.T_String_6 |
    C_call'45'l_90 MAlonzo.Code.Once.CCC.Label.T_Label_28 | C_ret_92 |
    C_push_94 T_Operand_36 |
    C_pop_96 MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 |
    C_nop_98 | C_ud2_100 | C_syscall_102 | C_jbe'45'fwd_104 |
    C_local'45'1_106 | C_jbe'45'fwd2_108 | C_jb'45'fwd2_110 |
    C_je'45'fwd3_112 | C_local'45'3_114 | C_local'45'2_116 |
    C_label_118 MAlonzo.Code.Once.CCC.Label.T_Label_28
-- Once.CCC.Target.X86-64.Syntax.Program
d_Program_120 :: ()
d_Program_120 = erased
-- Once.CCC.Target.X86-64.Syntax.Function
d_Function_122 = ()
data T_Function_122 = C_mkfun_132 Integer [T_Instr_44]
-- Once.CCC.Target.X86-64.Syntax.Function.name
d_name_128 :: T_Function_122 -> Integer
d_name_128 v0
  = case coe v0 of
      C_mkfun_132 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.Syntax.Function.body
d_body_130 :: T_Function_122 -> [T_Instr_44]
d_body_130 v0
  = case coe v0 of
      C_mkfun_132 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.Syntax.slot-size
d_slot'45'size_134 :: Integer
d_slot'45'size_134 = coe (8 :: Integer)
-- Once.CCC.Target.X86-64.Syntax.slots
d_slots_136 :: Integer -> Integer
d_slots_136 v0 = coe mulInt (coe v0) (coe d_slot'45'size_134)
-- Once.CCC.Target.X86-64.Syntax.sub-rsp-consumed
d_sub'45'rsp'45'consumed_140 ::
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  T_Operand_36 -> Integer
d_sub'45'rsp'45'consumed_140 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rax_10
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rbx_12
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rcx_14
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rdx_16
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rsi_18
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rdi_20
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rbp_22
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rsp_24
        -> case coe v1 of
             C_reg_38 v2 -> coe (0 :: Integer)
             C_mem_40 v2 -> coe (0 :: Integer)
             C_imm_42 v2
               -> coe
                    MAlonzo.Code.Data.Nat.Base.du__'47'__318 (coe v2)
                    (coe d_slot'45'size_134)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r8_26
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r9_28
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r10_30
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r12_34
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r13_36
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r14_38
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r15_40
        -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.Syntax.instr-consumed-slots
d_instr'45'consumed'45'slots_148 :: T_Instr_44 -> Integer
d_instr'45'consumed'45'slots_148 v0
  = case coe v0 of
      C_mov_46 v1 v2 -> coe (0 :: Integer)
      C_lea_48 v1 v2 -> coe (0 :: Integer)
      C_add_50 v1 v2 -> coe (0 :: Integer)
      C_sub_52 v1 v2
        -> case coe v1 of
             C_reg_38 v3 -> coe d_sub'45'rsp'45'consumed_140 (coe v3) (coe v2)
             C_mem_40 v3 -> coe (0 :: Integer)
             C_imm_42 v3 -> coe (0 :: Integer)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_sbb_54 v1 v2 -> coe (0 :: Integer)
      C_imul_56 v1 v2 -> coe (0 :: Integer)
      C_imul3_58 v1 v2 v3 -> coe (0 :: Integer)
      C_imul1_60 v1 -> coe (0 :: Integer)
      C_sar_62 v1 v2 -> coe (0 :: Integer)
      C_leax_64 v1 v2 v3 v4 v5 -> coe (0 :: Integer)
      C_cqto_66 -> coe (0 :: Integer)
      C_idiv_68 v1 -> coe (0 :: Integer)
      C_setcc_70 v1 v2 -> coe (0 :: Integer)
      C_movzb_72 v1 v2 -> coe (0 :: Integer)
      C_cmp_74 v1 v2 -> coe (0 :: Integer)
      C_test_76 v1 v2 -> coe (0 :: Integer)
      C_jmp_78 v1 -> coe (0 :: Integer)
      C_je_80 v1 -> coe (0 :: Integer)
      C_jne_82 v1 -> coe (0 :: Integer)
      C_jcc_84 v1 v2 -> coe (0 :: Integer)
      C_call_86 v1 -> coe (1 :: Integer)
      C_call'45'sym_88 v1 -> coe (1 :: Integer)
      C_call'45'l_90 v1 -> coe (1 :: Integer)
      C_ret_92 -> coe (0 :: Integer)
      C_push_94 v1 -> coe (1 :: Integer)
      C_pop_96 v1 -> coe (0 :: Integer)
      C_nop_98 -> coe (0 :: Integer)
      C_ud2_100 -> coe (0 :: Integer)
      C_syscall_102 -> coe (0 :: Integer)
      C_jbe'45'fwd_104 -> coe (0 :: Integer)
      C_local'45'1_106 -> coe (0 :: Integer)
      C_jbe'45'fwd2_108 -> coe (0 :: Integer)
      C_jb'45'fwd2_110 -> coe (0 :: Integer)
      C_je'45'fwd3_112 -> coe (0 :: Integer)
      C_local'45'3_114 -> coe (0 :: Integer)
      C_local'45'2_116 -> coe (0 :: Integer)
      C_label_118 v1 -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.Syntax.instrs-consumed-slots
d_instrs'45'consumed'45'slots_154 :: [T_Instr_44] -> Integer
d_instrs'45'consumed'45'slots_154
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v0 -> addInt (coe d_instr'45'consumed'45'slots_148 (coe v0))))
      (coe (0 :: Integer))
-- Once.CCC.Target.X86-64.Syntax.fstOffset
d_fstOffset_160 :: Integer
d_fstOffset_160 = coe (0 :: Integer)
-- Once.CCC.Target.X86-64.Syntax.sndOffset
d_sndOffset_162 :: Integer
d_sndOffset_162 = coe d_slot'45'size_134
-- Once.CCC.Target.X86-64.Syntax.tagOffset
d_tagOffset_164 :: Integer
d_tagOffset_164 = coe (0 :: Integer)
-- Once.CCC.Target.X86-64.Syntax.valueOffset
d_valueOffset_166 :: Integer
d_valueOffset_166 = coe d_slot'45'size_134
-- Once.CCC.Target.X86-64.Syntax.inlTag
d_inlTag_168 :: Integer
d_inlTag_168 = coe (0 :: Integer)
-- Once.CCC.Target.X86-64.Syntax.inrTag
d_inrTag_170 :: Integer
d_inrTag_170 = coe (1 :: Integer)
