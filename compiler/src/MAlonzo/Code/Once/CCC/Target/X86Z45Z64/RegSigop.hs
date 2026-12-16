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

module MAlonzo.Code.Once.CCC.Target.X86Z45Z64.RegSigop where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.String.Properties
import qualified MAlonzo.Code.Once.Arith.CmpOp
import qualified MAlonzo.Code.Once.Arith.Machine.Reciprocal
import qualified MAlonzo.Code.Once.Arith.Machine.TwoAddr
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Target.GpOrder
import qualified MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg

-- Once.CCC.Target.X86-64.RegSigop.imm32-bound
d_imm32'45'bound_10 :: Integer
d_imm32'45'bound_10 = coe (2147483648 :: Integer)
-- Once.CCC.Target.X86-64.RegSigop.eqR
d_eqR_12 ::
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 -> Bool
d_eqR_12 v0 v1
  = coe
      MAlonzo.Code.Data.String.Properties.d__'61''61'__86
      (coe
         MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42 (coe v0))
      (coe
         MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42 (coe v1))
-- Once.CCC.Target.X86-64.RegSigop.regOf
d_regOf_18 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Operand_36 ->
  Maybe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8
d_regOf_18 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mem_40 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.RegSigop.immOf
d_immOf_22 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Operand_36 ->
  Maybe Integer
d_immOf_22 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42 v2
           -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
         _ -> coe v1)
-- Once.CCC.Target.X86-64.RegSigop.readsM
d_readsM_28 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Mem_10 ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 -> Bool
d_readsM_28 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_base_12 v3
           -> coe d_eqR_12 (coe v3) (coe v1)
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_base'43'disp_14 v3 v4
           -> coe d_eqR_12 (coe v3) (coe v1)
         _ -> coe v2)
-- Once.CCC.Target.X86-64.RegSigop.readsO
d_readsO_42 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Operand_36 ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 -> Bool
d_readsO_42 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 v2
        -> coe d_eqR_12 (coe v2) (coe v1)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mem_40 v2
        -> coe d_readsM_28 (coe v2) (coe v1)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.RegSigop.scaled
d_scaled_54 :: Integer -> Bool
d_scaled_54 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         5 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         9 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ | coe geqInt (coe v0) (coe (9 :: Integer)) -> coe v1
         8 -> coe v1
         7 -> coe v1
         6 -> coe v1
         4 -> coe v1
         1 -> coe v1
         _ -> coe v1)
-- Once.CCC.Target.X86-64.RegSigop.scaleN3
d_scaleN3_58 ::
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  Integer ->
  Integer -> MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44
d_scaleN3_58 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_leax_64 (coe v0)
      (coe v1) (coe v1)
      (coe MAlonzo.Code.Data.Nat.Base.d_pred_196 (coe v2)) (coe v3)
-- Once.CCC.Target.X86-64.RegSigop.mulN
d_mulN_68 ::
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  Integer -> MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44
d_mulN_68 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_scaled_54 (coe v2))
      (coe d_scaleN3_58 (coe v0) (coe v1) (coe v2) (coe (0 :: Integer)))
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imul3_58 (coe v0)
         (coe v1) (coe v2))
-- Once.CCC.Target.X86-64.RegSigop.div-arch
d_div'45'arch_76 ::
  MAlonzo.Code.Once.Arith.Machine.Reciprocal.T_ReciprocalArch_30
d_div'45'arch_76
  = coe
      MAlonzo.Code.Once.Arith.Machine.Reciprocal.C_constructor_88
      d_eqR_12 (64 :: Integer)
      (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rax_10)
      (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rdx_16)
      (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32)
      (\ v0 v1 ->
         coe
           MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46
           (coe
              MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 (coe v0))
           (coe
              MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 (coe v1)))
      (\ v0 v1 ->
         coe
           MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46
           (coe
              MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 (coe v0))
           (coe
              MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42 (coe v1)))
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imul1_60)
      (\ v0 v1 ->
         coe
           MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_sub_52
           (coe
              MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 (coe v0))
           (coe
              MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 (coe v1)))
      (\ v0 v1 v2 ->
         coe
           MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_leax_64 (coe v0)
           (coe v1) (coe v2) (coe (1 :: Integer)) (coe (0 :: Integer)))
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_sar_62)
      d_mulN_68
-- Once.CCC.Target.X86-64.RegSigop.ccOf
d_ccOf_96 ::
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  Bool -> MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Cc_22
d_ccOf_96 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'lt_8
        -> if coe v1
             then coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cc'45'ge_30
             else coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cc'45'l_28
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'le_10
        -> if coe v1
             then coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cc'45'g_32
             else coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cc'45'le_34
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'gt_12
        -> if coe v1
             then coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cc'45'le_34
             else coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cc'45'g_32
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'ge_14
        -> if coe v1
             then coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cc'45'l_28
             else coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cc'45'ge_30
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'eq_16
        -> if coe v1
             then coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cc'45'ne_26
             else coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cc'45'e_24
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'ne_18
        -> if coe v1
             then coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cc'45'e_24
             else coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cc'45'ne_26
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.RegSigop.cmpI
d_cmpI_98 ::
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Operand_36 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
d_cmpI_98 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cmp_74
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 (coe v1))
         (coe v2))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_setcc_70
            (coe
               d_ccOf_96 (coe v0) (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
            (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rdx_16))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_movzb_72 (coe v1)
               (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rdx_16))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.CCC.Target.X86-64.RegSigop.arch
d_arch_106 ::
  MAlonzo.Code.Once.Arith.Machine.TwoAddr.T_TwoAddrArch_8
d_arch_106
  = coe
      MAlonzo.Code.Once.Arith.Machine.TwoAddr.C_constructor_102 d_eqR_12
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38)
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42)
      d_regOf_18 d_immOf_22 d_readsO_42
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46)
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_add_50)
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_sub_52)
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imul_56)
      (MAlonzo.Code.Once.Arith.Machine.Reciprocal.d_divide_184
         (coe d_div'45'arch_76))
      (\ v0 v1 v2 ->
         coe
           MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_leax_64 (coe v0)
           (coe v1) (coe v2) (coe (1 :: Integer)) (coe (0 :: Integer)))
      (\ v0 v1 v2 ->
         coe
           MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_lea_48 (coe v0)
           (coe
              MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_base'43'disp_14
              (coe v1) (coe v2)))
      d_mulN_68 d_scaled_54 d_scaleN3_58 d_cmpI_98
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_ud2_100)
      (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rdx_16)
      d_imm32'45'bound_10
-- Once.CCC.Target.X86-64.RegSigop.reg-ops
d_reg'45'ops_120 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_872
d_reg'45'ops_120
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_constructor_934
      (\ v0 v1 v2 ->
         coe
           MAlonzo.Code.Once.Arith.Machine.TwoAddr.du_inline'63'_516
           (coe d_arch_106) v2)
      (\ v0 v1 v2 v3 ->
         coe
           MAlonzo.Code.Once.Arith.Machine.TwoAddr.du_inlineL_524
           (coe d_arch_106) v2 v3)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
      (coe MAlonzo.Code.Data.Nat.Base.d_pred_196 (coe (2 :: Integer)))
      (coe
         MAlonzo.Code.Once.Target.GpOrder.du_sclob_94
         (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_gp'45'order_52))
      (\ v0 v1 v2 v3 ->
         coe
           MAlonzo.Code.Once.Arith.Machine.TwoAddr.du_killsL_534
           (coe d_arch_106) v2 v3)
-- Once.CCC.Target.X86-64.RegSigop.rsigop-x86
d_rsigop'45'x86_126 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Operand_36] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
d_rsigop'45'x86_126 ~v0 ~v1 v2 v3 v4
  = du_rsigop'45'x86_126 v2 v3 v4
du_rsigop'45'x86_126 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Operand_36] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
du_rsigop'45'x86_126 v0 v1 v2
  = coe
      MAlonzo.Code.Once.Arith.Machine.TwoAddr.du_rsigop_570
      (coe d_arch_106) (coe v0) (coe v1) (coe v2)
