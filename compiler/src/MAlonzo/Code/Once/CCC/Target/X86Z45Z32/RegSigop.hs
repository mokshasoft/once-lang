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

module MAlonzo.Code.Once.CCC.Target.X86Z45Z32.RegSigop where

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
import qualified MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Target.GpOrder
import qualified MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg

-- Once.CCC.Target.X86-32.RegSigop.imm32-bound
d_imm32'45'bound_10 :: Integer
d_imm32'45'bound_10 = coe (2147483648 :: Integer)
-- Once.CCC.Target.X86-32.RegSigop.eqR
d_eqR_12 ::
  MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8 -> Bool
d_eqR_12 v0 v1
  = coe
      MAlonzo.Code.Data.String.Properties.d__'61''61'__86
      (coe
         MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.d_showReg_26 (coe v0))
      (coe
         MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.d_showReg_26 (coe v1))
-- Once.CCC.Target.X86-32.RegSigop.regOf
d_regOf_18 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Operand_34 ->
  Maybe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8
d_regOf_18 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.RegSigop.immOf
d_immOf_22 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Operand_34 ->
  Maybe Integer
d_immOf_22 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40 v2
           -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
         _ -> coe v1)
-- Once.CCC.Target.X86-32.RegSigop.readsM
d_readsM_28 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Mem_10 ->
  MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8 -> Bool
d_readsM_28 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_base_12 v3
           -> coe d_eqR_12 (coe v3) (coe v1)
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_base'43'disp_14 v3 v4
           -> coe d_eqR_12 (coe v3) (coe v1)
         _ -> coe v2)
-- Once.CCC.Target.X86-32.RegSigop.readsO
d_readsO_42 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Operand_34 ->
  MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8 -> Bool
d_readsO_42 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36 v2
        -> coe d_eqR_12 (coe v2) (coe v1)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mem_38 v2
        -> coe d_readsM_28 (coe v2) (coe v1)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.RegSigop.scaled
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
-- Once.CCC.Target.X86-32.RegSigop.scaleN3
d_scaleN3_58 ::
  MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8 ->
  Integer ->
  Integer -> MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42
d_scaleN3_58 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_leax_66 (coe v0)
      (coe v1) (coe v1)
      (coe MAlonzo.Code.Data.Nat.Base.d_pred_196 (coe v2)) (coe v3)
-- Once.CCC.Target.X86-32.RegSigop.mulN
d_mulN_68 ::
  MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8 ->
  Integer -> MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42
d_mulN_68 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_scaled_54 (coe v2))
      (coe d_scaleN3_58 (coe v0) (coe v1) (coe v2) (coe (0 :: Integer)))
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imul3_60 (coe v0)
         (coe v1) (coe v2))
-- Once.CCC.Target.X86-32.RegSigop.div-arch
d_div'45'arch_76 ::
  MAlonzo.Code.Once.Arith.Machine.Reciprocal.T_ReciprocalArch_30
d_div'45'arch_76
  = coe
      MAlonzo.Code.Once.Arith.Machine.Reciprocal.C_constructor_88
      d_eqR_12 (32 :: Integer)
      (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_eax_10)
      (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16)
      (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_ecx_14)
      (\ v0 v1 ->
         coe
           MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
           (coe
              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36 (coe v0))
           (coe
              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36 (coe v1)))
      (\ v0 v1 ->
         coe
           MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44
           (coe
              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36 (coe v0))
           (coe
              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40 (coe v1)))
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imul1_62)
      (\ v0 v1 ->
         coe
           MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54
           (coe
              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36 (coe v0))
           (coe
              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36 (coe v1)))
      (\ v0 v1 v2 ->
         coe
           MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_leax_66 (coe v0)
           (coe v1) (coe v2) (coe (1 :: Integer)) (coe (0 :: Integer)))
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sar_64)
      d_mulN_68
-- Once.CCC.Target.X86-32.RegSigop.ccOf
d_ccOf_96 ::
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  Bool -> MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Cc_20
d_ccOf_96 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'lt_8
        -> if coe v1
             then coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'ge_28
             else coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'l_26
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'le_10
        -> if coe v1
             then coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'g_30
             else coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'le_32
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'gt_12
        -> if coe v1
             then coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'le_32
             else coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'g_30
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'ge_14
        -> if coe v1
             then coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'l_26
             else coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'ge_28
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'eq_16
        -> if coe v1
             then coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'ne_24
             else coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'e_22
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'ne_18
        -> if coe v1
             then coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'e_22
             else coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cc'45'ne_24
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-32.RegSigop.cmpI
d_cmpI_98 ::
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Operand_34 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_cmpI_98 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_cmp_76
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36 (coe v1))
         (coe v2))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_setcc_72
            (coe
               d_ccOf_96 (coe v0) (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
            (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_movzb_74 (coe v1)
               (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.CCC.Target.X86-32.RegSigop.arch
d_arch_106 ::
  MAlonzo.Code.Once.Arith.Machine.TwoAddr.T_TwoAddrArch_8
d_arch_106
  = coe
      MAlonzo.Code.Once.Arith.Machine.TwoAddr.C_constructor_102 d_eqR_12
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_reg_36)
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imm_40)
      d_regOf_18 d_immOf_22 d_readsO_42
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_mov_44)
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_add_52)
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_sub_54)
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_imul_58)
      (MAlonzo.Code.Once.Arith.Machine.Reciprocal.d_divide_184
         (coe d_div'45'arch_76))
      (\ v0 v1 v2 ->
         coe
           MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_leax_66 (coe v0)
           (coe v1) (coe v2) (coe (1 :: Integer)) (coe (0 :: Integer)))
      (\ v0 v1 v2 ->
         coe
           MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_lea_46 (coe v0)
           (coe
              MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_base'43'disp_14
              (coe v1) (coe v2)))
      d_mulN_68 d_scaled_54 d_scaleN3_58 d_cmpI_98
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.C_ud2_98)
      (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.C_edx_16)
      d_imm32'45'bound_10
-- Once.CCC.Target.X86-32.RegSigop.reg-ops
d_reg'45'ops_120 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_874
d_reg'45'ops_120
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_constructor_936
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
      (coe MAlonzo.Code.Data.Nat.Base.d_pred_196 (coe (4 :: Integer)))
      (coe
         MAlonzo.Code.Once.Target.GpOrder.du_sclob_94
         (coe MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.d_gp'45'order_36))
      (\ v0 v1 v2 v3 ->
         coe
           MAlonzo.Code.Once.Arith.Machine.TwoAddr.du_killsL_534
           (coe d_arch_106) v2 v3)
-- Once.CCC.Target.X86-32.RegSigop.rsigop-x86-32
d_rsigop'45'x86'45'32_126 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Operand_34] ->
  MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
d_rsigop'45'x86'45'32_126 ~v0 ~v1 v2 v3 v4
  = du_rsigop'45'x86'45'32_126 v2 v3 v4
du_rsigop'45'x86'45'32_126 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Operand_34] ->
  MAlonzo.Code.Once.Target.X86Z45Z32.PhysReg.T_Reg_8 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z32.Syntax.T_Instr_42]
du_rsigop'45'x86'45'32_126 v0 v1 v2
  = coe
      MAlonzo.Code.Once.Arith.Machine.TwoAddr.du_rsigop_570
      (coe d_arch_106) (coe v0) (coe v1) (coe v2)
